module PartialEvaluation

open AST

[<Literal>]
let OPTIMIZATION_FUEL = 1000


type internal OptResult<'E, 'T> = {
    /// Current expression being explored, possibly containing interpreter pointers.
    Current: Node<'E, 'T>

    /// Current interpreter environment, used for further reductions.
    Env: Interpreter.RuntimeEnv<'E, 'T>

    /// Remaining fuel for further reductions. When it reaches zero, the optimization stops.
    Fuel: int

    /// Whether the current expression has changed since the last reduction.
    Changed: bool
}


type LoopBodyEffects =
    | TrackedLocalWrites of Set<string>
    | UnmodeledEffects


let internal INITIAL_ENV: Interpreter.RuntimeEnv<'E, 'T> = {
    Reader = None
    Printer = None
    Mutables = Map.empty
    Heap = Map.empty
    PtrInfo = Map.empty
}


/// Whether the node is a simple value that does not need further reduction.
let internal isSimpleValue (node: Node<'E, 'T>) =
    match node.Expr with
    | Lambda _ -> false
    | _ -> Interpreter.isValue node


/// Whether a loop expression is pure, i.e., does not contain any side effects that are not tracked
/// by the interpreter's runtime environment attached to the loop. Tracked local assignments are
/// handled separately by classifyLoopEffects.
let rec internal isPureLoop (node: Node<'E, 'T>) (env: Interpreter.RuntimeEnv<'E, 'T>) =
    match node.Expr with
    | Var _ | BoolVal _ | IntVal _ | FloatVal _ | StringVal _ | UnitVal -> true
    | Add (lhs, rhs) | Sub (lhs, rhs) | Mult (lhs, rhs) | Div (lhs, rhs) | Mod (lhs, rhs)
    | Min (lhs, rhs) | Max (lhs, rhs) | And (lhs, rhs) | Or (lhs, rhs)
    | Eq(lhs, rhs) | Less(lhs, rhs) | LessEq(lhs, rhs) | Greater(lhs, rhs) | GreaterEq(lhs, rhs) ->
        isPureLoop lhs env && isPureLoop rhs env
    | Not arg | Sqrt arg | Ascription (_, arg) | Type (_, _, arg) -> isPureLoop arg env
    // | Copy arg -> isPureLoop arg env
    // | ArrayLength target -> isPureLoop target env
    // | ArrayElem(target, index) -> isPureLoop target env && isPureLoop index env
    // | ArraySlice(target, start, length) -> isPureLoop target env &&
    //                                        isPureLoop start env &&
    //                                        isPureLoop length env
    // | FieldSelect(target, _) -> isPureLoop target env
    // | If(condition, ifTrue, ifFalse) -> isPureLoop condition env &&
    //                                     isPureLoop ifTrue env &&
    //                                     isPureLoop ifFalse env
    // | LetRec(_, _, init, scope) | LetMut(_, init, scope)
    // | Let(_, init, scope) | LetT(_, _, init, scope) ->
    //     isPureLoop init env && isPureLoop scope env
    | Seq nodes ->
        nodes |> List.forall (fun n -> isPureLoop n env)
    | Assign({ Expr = FieldSelect _}, _)
    | Assign({ Expr = ArrayElem _ }, _)
    | Print _ | PrintLn _ | ReadInt | ReadFloat
    | Application _ | Pointer _ | Assertion _ | Assign _ -> false
    | StructCons _ | UnionCons _ | ArrayCons _
    | Match _ | Lambda _ | While _ | DoWhile _ -> false
    | _ -> false


let rec internal classifyLoopEffects (env: Interpreter.RuntimeEnv<'E, 'T>)
    (node: Node<'E, 'T>): LoopBodyEffects =
    match node.Expr with
    | Assign({ Expr = Var name }, rhs) when Map.containsKey name env.Mutables
                                            && isPureLoop rhs env ->
        TrackedLocalWrites (Set.singleton name)
    | LetMut(name, init, scope) ->
        // Scope-aware effects for loop bodies containing a local mutable binding.
        let initEffects = classifyLoopEffects env init
        let scopeEnv = { env with Mutables = env.Mutables.Add(name, init) }
        let scopeEffects = classifyLoopEffects scopeEnv scope
        match initEffects, scopeEffects with
        | TrackedLocalWrites initWrites, TrackedLocalWrites scopeWrites ->
            // Writes to this binder are local to its lexical scope; initializer writes happen
            // before the binder is introduced and therefore remain observable outside it.
            // Remove writes to the binder from the scope's **escaping** effects.
            // Writes to outer tracked mutables in init and scope, remain externally observable.
            TrackedLocalWrites (Set.union initWrites (Set.remove name scopeWrites))
        | _ -> UnmodeledEffects
    | Seq nodes ->
        let effects = nodes |> List.map (classifyLoopEffects env)
        if List.exists (fun e -> e = UnmodeledEffects) effects then UnmodeledEffects
        else
            let tracked = effects |> List.choose (function TrackedLocalWrites s -> Some s | _ -> None)
            TrackedLocalWrites (Set.unionMany tracked)
    | _ when isPureLoop node env -> TrackedLocalWrites Set.empty
    | _ -> UnmodeledEffects


/// Whether the AST node and any of its descendants contain a pointer, which would make it
/// unsafe to reduce with partial evaluation.
let rec internal containsPointer (node: Node<'E, 'T>) =
    match node.Expr with
    | Pointer _ -> true
    | Add (lhs, rhs)
    | Sub (lhs, rhs)
    | Mult (lhs, rhs)
    | Div (lhs, rhs)
    | Mod (lhs, rhs)
    | Min (lhs, rhs)
    | Max (lhs, rhs)
    | And (lhs, rhs)
    | Or (lhs, rhs)
    | Eq (lhs, rhs)
    | Less (lhs, rhs)
    | LessEq (lhs, rhs)
    | Greater (lhs, rhs)
    | GreaterEq (lhs, rhs) -> containsPointer lhs || containsPointer rhs
    | Not arg
    | Sqrt arg
    | Print arg
    | PrintLn arg
    | Assertion arg
    | Ascription (_, arg) -> containsPointer arg
    | If (cond, ifTrue, ifFalse) -> containsPointer cond ||
                                    containsPointer ifTrue || containsPointer ifFalse
    | Seq nodes -> List.exists containsPointer nodes
    | Type (_, _, scope) -> containsPointer scope
    | Let(_, init, scope) -> containsPointer init || containsPointer scope
    | LetT(_, _, init, scope) -> containsPointer init || containsPointer scope
    | LetRec(_, _, init, scope) -> containsPointer init || containsPointer scope
    | LetMut(_, init, scope) -> containsPointer init || containsPointer scope
    | Assign(target, value) -> containsPointer target || containsPointer value
    | While(cond, body) -> containsPointer cond || containsPointer body
    | DoWhile(body, cond) -> containsPointer body || containsPointer cond
    | Lambda (_, body) -> containsPointer body
    | Application (func, args) -> containsPointer func || List.exists containsPointer args
    | StructCons fields -> List.exists (fun (_, child) -> containsPointer child) fields
    | FieldSelect (target, _) -> containsPointer target
    | ArrayCons (length, init) -> containsPointer length || containsPointer init
    | ArrayElem (target, index) -> containsPointer target || containsPointer index
    | ArrayLength target -> containsPointer target
    | ArraySlice (target, start, length) -> containsPointer target ||
                                            containsPointer start ||
                                            containsPointer length
    | Copy arg -> containsPointer arg
    | UnionCons (_, cons) -> containsPointer cons
    | Match (expr, tuples) -> containsPointer expr ||
                              List.exists (fun (_, _, body) -> containsPointer body) tuples
    | _ -> false


/// Whether the AST node and any of its descendants contain a captured mutable variable.
/// Avoid exposing heap-promotion intermediates to partial evaluation.
let rec internal containsCapturedMutable (node: Node<'E, 'T>) =
    match node.Expr with
    | LetMut(name, init, scope) ->
        let captured = ASTUtil.capturedVars scope |> Set.contains name
        captured || containsCapturedMutable init || containsCapturedMutable scope
    | Add (lhs, rhs)
    | Sub (lhs, rhs)
    | Mult (lhs, rhs)
    | Div (lhs, rhs)
    | Mod (lhs, rhs)
    | Min (lhs, rhs)
    | Max (lhs, rhs)
    | And (lhs, rhs)
    | Or (lhs, rhs)
    | Eq (lhs, rhs)
    | Less (lhs, rhs)
    | LessEq (lhs, rhs)
    | Greater (lhs, rhs)
    | GreaterEq (lhs, rhs) -> containsCapturedMutable lhs || containsCapturedMutable rhs
    | Not arg
    | Sqrt arg
    | Print arg
    | PrintLn arg
    | Assertion arg
    | Ascription (_, arg) -> containsCapturedMutable arg
    | If(condition, ifTrue, ifFalse) -> containsCapturedMutable condition ||
                                        containsCapturedMutable ifTrue ||
                                        containsCapturedMutable ifFalse
    | Seq nodes -> List.exists containsCapturedMutable nodes
    | Type (_, _, scope) -> containsCapturedMutable scope
    | Let(_, init, scope)
    | LetT(_, _, init, scope)
    | LetRec(_, _, init, scope) ->
        containsCapturedMutable init || containsCapturedMutable scope
    | Assign(target, value) ->
        containsCapturedMutable target || containsCapturedMutable value
    | While(cond, body)
    | DoWhile(body, cond) -> containsCapturedMutable cond || containsCapturedMutable body
    | Lambda (_, body) -> containsCapturedMutable body
    | Application (func, args) ->
        containsCapturedMutable func || List.exists containsCapturedMutable args
    | StructCons fields -> List.exists (fun (_, child) -> containsCapturedMutable child) fields
    | FieldSelect (target, _) -> containsCapturedMutable target
    | ArrayCons (length, init) -> containsCapturedMutable length || containsCapturedMutable init
    | ArrayElem (target, index) ->
        containsCapturedMutable target || containsCapturedMutable index
    | ArrayLength target -> containsCapturedMutable target
    | ArraySlice (target, start, length) ->
        containsCapturedMutable target ||
        containsCapturedMutable start ||
        containsCapturedMutable length
    | Copy arg -> containsCapturedMutable arg
    | UnionCons (_, cons) -> containsCapturedMutable cons
    | Match (expr, tuples) ->
        containsCapturedMutable expr ||
        List.exists (fun (_, _, body) -> containsCapturedMutable body) tuples
    | _ -> false


/// Whether the AST node and any of its descendants contain a loop, which would make it possibly
/// unsafe for unrolling with the Interpreter's reduction function.
let rec internal containsLoop (node: Node<'E, 'T>) =
    match node.Expr with
    | While _ -> true
    | DoWhile _ -> true
    | Add (lhs, rhs)
    | Sub (lhs, rhs)
    | Mult (lhs, rhs)
    | Div (lhs, rhs)
    | Mod (lhs, rhs)
    | Min (lhs, rhs)
    | Max (lhs, rhs)
    | And (lhs, rhs)
    | Or (lhs, rhs)
    | Eq (lhs, rhs)
    | Less (lhs, rhs)
    | LessEq (lhs, rhs)
    | Greater (lhs, rhs)
    | GreaterEq (lhs, rhs) -> containsLoop lhs || containsLoop rhs
    | Not arg
    | Sqrt arg
    | Print arg
    | PrintLn arg
    | Assertion arg
    | Ascription (_, arg) -> containsLoop arg
    | If (cond, ifTrue, ifFalse) -> containsLoop cond ||
                                    containsLoop ifTrue || containsLoop ifFalse
    | Seq nodes -> List.exists containsLoop nodes
    | Type (_, _, scope) -> containsLoop scope
    | Let(_, init, scope) -> containsLoop init || containsLoop scope
    | LetT(_, _, init, scope) -> containsLoop init || containsLoop scope
    | LetRec(_, _, init, scope) -> containsLoop init || containsLoop scope
    | LetMut(_, init, scope) -> containsLoop init || containsLoop scope
    | Assign(target, value) -> containsLoop target || containsLoop value
    | Lambda (_, body) -> containsLoop body
    | Application (func, args) -> containsLoop func || List.exists containsLoop args
    | StructCons fields -> List.exists (fun (_, child) -> containsLoop child) fields
    | FieldSelect (target, _) -> containsLoop target
    | ArrayCons (length, init) -> containsLoop length || containsLoop init
    | ArrayElem (target, index) -> containsLoop target || containsLoop index
    | ArrayLength target -> containsLoop target
    | ArraySlice (target, start, length) -> containsLoop target ||
                                            containsLoop start ||
                                            containsLoop length
    | Copy arg -> containsLoop arg
    | UnionCons (_, cons) -> containsLoop cons
    | Match (expr, tuples) -> containsLoop expr ||
                              List.exists (fun (_, _, body) -> containsLoop body) tuples
    | _ -> false


/// Whether the runtime environment has no I/O handlers, allowing safe reduction of expressions.
let internal isPreservingIO(env: Interpreter.RuntimeEnv<'E, 'T>) =
    Option.isNone env.Reader && Option.isNone env.Printer


/// Whether the runtime environment allows for pointer instances and pointer
/// operations, which cannot be safely reduced with partial evaluation.
/// Negating it gives a simple (naive) way to ensure no pointer instances are included in the AST.
let internal admitsPointer (env: Interpreter.RuntimeEnv<'E, 'T>) =
    not (Map.isEmpty env.Heap && Map.isEmpty env.PtrInfo)


/// Whether the runtime environment has no I/O handlers and no heap allocations.
/// Simple (naive) way to ensure no pointer instances are included in the AST.
let internal isReductionSafe (env: Interpreter.RuntimeEnv<'E, 'T>) =
    (isPreservingIO env) && not (admitsPointer env)


/// Whether the current state is a static candidate that was safely simulated to a reduced value.
let internal isStaticCandidate (state: OptResult<'E, 'T>) =
    isReductionSafe state.Env && isSimpleValue state.Current


/// Accept a reduction result if it is safe, otherwise fallback to the previous state with the remaining fuel.
let internal acceptReduction (fallback: OptResult<'E, 'T>)
                             (reduct: OptResult<'E, 'T>): OptResult<'E, 'T> =
    if isReductionSafe reduct.Env then reduct
    else { fallback with Fuel = reduct.Fuel }


/// Reduce a node and recursively process the result, or visit its children if stuck.
/// Main partial evaluation function / loop to Reduce Expressions and Subexpressions.
/// The fuel parameter is used to limit the number of reductions performed, to avoid infinite loops.
/// Loop flow:
/// 1. Attempt to reduce the node e into e' using the interpreter's reduction function.
/// 2. If reduction succeeds with a safe environment (no mutables, I/O or pointers),
///     recursively reduce the result e' with decremented fuel.
/// 3. If the node is a simple value (e.g., a literal, not a lambda),
///     return it as-is without further reduction.
/// 4. If reduction fails or the environment is unsafe, recursively
///     reduce / optimize the node's children expressions.
/// 5. Retry the rebuilt parent only when its children changed, avoiding repeated traversal.
let rec internal partialEval (state: OptResult<'E, 'T>) : OptResult<'E, 'T> =
    let node, env, fuel = state.Current, state.Env, state.Fuel
    let capturedMutableGuard = containsCapturedMutable node
    if state.Fuel <= 0 || capturedMutableGuard then state
    else
        if containsLoop node then
            // Avoid unrolling potentially dynamic loops, which may lead to partial simulation.
            let optResult = partialEvalChildren { state with Fuel = fuel - 1 }
            acceptReduction state optResult
        else
            // Guaranteed to change, otherwise it does not reduce and produces None.
            match Interpreter.reduce env node with
            | Some(env', reduced) when isReductionSafe env' ->
                let reducedState = { Current = reduced; Env = env';
                                     Fuel = fuel - 1; Changed = true }
                partialEval reducedState
            | None when isSimpleValue node -> state
            | _ ->
                let optResult = partialEvalChildren { state with Fuel = fuel - 1 }
                acceptReduction state optResult

and internal partialEvalChildren (state: OptResult<'E, 'T>): OptResult<'E, 'T> =
    let node, env, fuel = state.Current, state.Env, state.Fuel
    if fuel <= 0 then { state with Changed = false }
    else
        match node.Expr with
        | Var _ -> { Current = node; Env = env; Fuel = fuel; Changed = false }
        | Add(lhs, rhs)         -> reduceBinaryNode state (fun l r -> Add(l, r)) lhs rhs
        | Sub(lhs, rhs)         -> reduceBinaryNode state (fun l r -> Sub(l, r)) lhs rhs
        | Mult(lhs, rhs)        -> reduceBinaryNode state (fun l r -> Mult(l, r)) lhs rhs
        | Div(lhs, rhs)         -> reduceBinaryNode state (fun l r -> Div(l, r)) lhs rhs
        | Mod(lhs, rhs)         -> reduceBinaryNode state (fun l r -> Mod(l, r)) lhs rhs
        | Min(lhs, rhs)         -> reduceBinaryNode state (fun l r -> Min(l, r)) lhs rhs
        | Max(lhs, rhs)         -> reduceBinaryNode state (fun l r -> Max(l, r)) lhs rhs
        | And(lhs, rhs)         -> reduceBinaryNode state (fun l r -> And(l, r)) lhs rhs
        | Or(lhs, rhs)          -> reduceBinaryNode state (fun l r -> Or(l, r)) lhs rhs
        | Eq(lhs, rhs)          -> reduceBinaryNode state (fun l r -> Eq(l, r)) lhs rhs
        | Less(lhs, rhs)        -> reduceBinaryNode state (fun l r -> Less(l, r)) lhs rhs
        | LessEq(lhs, rhs)      -> reduceBinaryNode state (fun l r -> LessEq(l, r)) lhs rhs
        | Greater(lhs, rhs)     -> reduceBinaryNode state (fun l r -> Greater(l, r)) lhs rhs
        | GreaterEq(lhs, rhs)   -> reduceBinaryNode state (fun l r -> GreaterEq(l, r)) lhs rhs
        | Not(arg)              -> reduceUnaryNode state Not arg
        | Sqrt(arg)             -> reduceUnaryNode state Sqrt arg
        | Print(arg)            -> reduceUnaryNode state Print arg
        | PrintLn(arg)          -> reduceUnaryNode state PrintLn arg
        | If(condition, ifTrue, ifFalse) ->
            let condState = { state with Current = condition; Changed = false }
            let condition' = acceptReduction condState (partialEval condState)
            match condition'.Current.Expr with
            | BoolVal true ->
                let ifTrueState = { condition' with Current = ifTrue; Changed = false }
                acceptReduction { ifTrueState with Changed = true } (partialEval ifTrueState)
            | BoolVal false ->
                let ifFalseState = { condition' with Current = ifFalse; Changed = false }
                acceptReduction { ifFalseState with Changed = true } (partialEval ifFalseState)
            | _ ->
                let ifTrueState = { condition' with Current = ifTrue; Changed = false }
                let ifTrueState' = acceptReduction ifTrueState (partialEval ifTrueState)

                let ifFalseState = { condition' with Current = ifFalse; Changed = false }
                let ifFalseState' = acceptReduction ifFalseState (partialEval ifFalseState)

                let changed = condition'.Changed || ifTrueState'.Changed || ifFalseState'.Changed
                let rebuilt = { node with Expr = If(condition'.Current,
                                                    ifTrueState'.Current,
                                                    ifFalseState'.Current) }
                let rebuiltState = { ifFalseState' with Current = rebuilt; Changed = changed }
                retryParentReduction changed rebuiltState
        | Seq nodes ->
            let nodes', state' = reduceList nodes state
            let nodes', state' = if isReductionSafe state'.Env then (nodes', state')
                                 else (nodes, { state with Fuel = state'.Fuel })

            let rebuilt = { node with Expr = Seq(nodes') }
            let rebuiltState = { state' with Current = rebuilt }
            retryParentReduction state'.Changed rebuiltState
        | Type(name, def, scope)    -> reduceUnaryNode state (fun sc -> Type(name, def, sc)) scope
        | Ascription(tpe, arg)      -> reduceUnaryNode state (fun n -> Ascription(tpe, n)) arg
        | Assertion(arg)            -> reduceUnaryNode state Assertion arg
        | Let(name, init, scope) -> // Assumes a stuck reduction of the initializer
            let initState = { state with Current = init; Changed = false }
            let init' = acceptReduction initState (partialEval initState)

            let scopeState = { init' with Current = scope; Changed = false }
            let scope' = acceptReduction scopeState (partialEval scopeState)

            let rebuilt = { node with Expr = Let(name, init'.Current, scope'.Current) }
            let rebuiltState = { scope' with Current = rebuilt
                                             Changed = init'.Changed || scope'.Changed }
            retryParentReduction (init'.Changed || scope'.Changed) rebuiltState
        | LetT(name, tpe, init, scope) -> // Assumes a stuck reduction of the initializer
            let initState = { state with Current = init; Changed = false }
            let init' = acceptReduction initState (partialEval initState)

            let scopeState = { init' with Current = scope; Changed = false }
            let scope' = acceptReduction scopeState (partialEval scopeState)

            let rebuilt = { node with Expr = LetT(name, tpe, init'.Current, scope'.Current) }
            let rebuiltState = { scope' with Current = rebuilt
                                             Changed = init'.Changed || scope'.Changed }
            retryParentReduction (init'.Changed || scope'.Changed) rebuiltState
        | LetRec(name, tpe, init, scope) -> // Assumes a stuck reduction of the initializer
            let initState = { state with Current = init; Changed = false }
            let init' = acceptReduction initState (partialEval initState)

            let scopeState = { init' with Current = scope; Changed = false }
            let scope' = acceptReduction scopeState (partialEval scopeState)

            let rebuilt = { node with Expr = LetRec(name, tpe, init'.Current, scope'.Current) }
            let rebuiltState = { scope' with Current = rebuilt
                                             Changed = init'.Changed || scope'.Changed }
            retryParentReduction (init'.Changed || scope'.Changed) rebuiltState
        | LetMut(name, init, scope) -> // Assumes a stuck reduction of the initializer
            let initState = { state with Current = init; Changed = false }
            let init' = acceptReduction initState (partialEval initState)

            let prepEnv =
                match Interpreter.isValue init'.Current with
                | true -> { init'.Env with Mutables = Map.add name init'.Current init'.Env.Mutables }
                | false -> init'.Env

            let scopeState = { init' with Current = scope; Changed = false; Env = prepEnv }
            let scope' = acceptReduction scopeState (partialEval scopeState)

            let finalBindValue =
                Map.tryFind name scope'.Env.Mutables
                |> Option.defaultValue init'.Current

            let rebuilt = { node with Expr = LetMut(name, finalBindValue, scope'.Current) }
            // Restore the original mutable binding from the scope surrounding the mutable declaration.
            // If outer value bound value exists, restore it; otherwise remove the binding from the mutables map.
            let restoredBinding =
                match Map.tryFind name init'.Env.Mutables with
                | Some vl   -> scope'.Env.Mutables |> Map.add name vl
                | None      -> scope'.Env.Mutables |> Map.remove name
            let rebuiltState = { scope' with Current = rebuilt
                                             Env.Mutables = restoredBinding;
                                             Changed = init'.Changed || scope'.Changed }
            retryParentReduction (init'.Changed || scope'.Changed) rebuiltState
        | Assign(target, value) ->
            let target' =
                let targetState = { state with Current = target; Changed = false }
                match target.Expr with
                | Var _ -> targetState
                | ArrayElem(arr, index) ->
                    let arrTargetState = { targetState with Current = arr; Changed = false }
                    let arrTarget' = acceptReduction arrTargetState (partialEval arrTargetState)

                    let indexState = { arrTarget' with Current = index; Changed = false }
                    let index' = acceptReduction indexState (partialEval indexState)

                    let rebuiltTarget = { target with Expr = ArrayElem(arrTarget'.Current, index'.Current) }
                    { index' with Current = rebuiltTarget
                                  Changed = arrTarget'.Changed || index'.Changed }
                | FieldSelect(structTarget, field) ->
                    let structTargetState = { targetState with Current = structTarget; Changed = false }
                    let structTarget' = acceptReduction structTargetState (partialEval structTargetState)

                    let rebuiltTarget = { target with Expr = FieldSelect(structTarget'.Current, field) }
                    { structTarget' with Current = rebuiltTarget }
                | _ -> failwith "Invalid assignment target in partial evaluation optimisation."

            let valueState = { target' with Current = value; Changed = false }
            let value' = acceptReduction valueState (partialEval valueState)

            let rebuilt = { node with Expr = Assign(target'.Current, value'.Current) }
            let rebuiltState = { value' with Current = rebuilt
                                             Changed = target'.Changed || value'.Changed }
            retryParentReduction (target'.Changed || value'.Changed) rebuiltState

        | While(cond, body) ->
            // Speculatively unroll only when each iteration is statically simulatable. Avoid
            // unrolling potentially dynamic loops through the Interpreter reduction.
            let candidateState = { state with Current = node; Changed = false }
            match tryUnrollWhile candidateState cond body with
            | Some unrolled, _ -> unrolled
            | None, remFuel ->
                residualizeLoop node cond body (fun c b -> While(c, b)) { state with Fuel = remFuel }
        | DoWhile(body, cond) ->
            // A do-while executes its body before testing the condition. Speculatively unroll only
            // when each iteration is statically simulatable, without the Interpreter reduction.
            let candidateState = { state with Current = node; Changed = false }
            match tryUnrollDoWhile candidateState cond body with
            | Some unrolled, _ -> unrolled
            | None, remFuel ->
                residualizeLoop node cond body (fun c b -> DoWhile(b, c)) { state with Fuel = remFuel }

        | Lambda(args, body) -> reduceUnaryNode state (fun b -> Lambda(args, b)) body
        | Application(func, args) ->
            let funcState = { state with Current = func; Changed = false }
            let func' = acceptReduction funcState (partialEval funcState)

            let args', argsState = reduceList args func'
            let args', argsState = if isReductionSafe argsState.Env then (args', argsState)
                                   else (args, func')

            let rebuilt = { node with Expr = Application(func'.Current, args') }
            let rebuiltState = { argsState with Current = rebuilt
                                                Changed = func'.Changed || argsState.Changed }
            retryParentReduction (func'.Changed || argsState.Changed) rebuiltState

        | StructCons fields ->
            let fieldNames, fieldChildren = fields |> List.unzip
            let fieldsChildren', state' = reduceList fieldChildren state
            let fieldsChildren', state' = if isReductionSafe state'.Env then (fieldsChildren', state')
                                          else (fieldChildren, state)

            let fields' = List.zip fieldNames fieldsChildren'
            let rebuilt = { node with Expr = StructCons(fields') }
            let rebuiltState = { state' with Current = rebuilt }
            retryParentReduction state'.Changed rebuiltState
        | FieldSelect(target, field) ->
            reduceUnaryNode state (fun t -> FieldSelect(t, field)) target
        | UnionCons(label, cons) ->
            reduceUnaryNode state (fun c -> UnionCons(label, c)) cons
        | ArrayCons(length, init) ->
            reduceBinaryNode state (fun l i -> ArrayCons(l, i)) length init
        | ArrayElem(target, index) ->
            reduceBinaryNode state (fun t i -> ArrayElem(t, i)) target index
        | ArrayLength target ->
            reduceUnaryNode state ArrayLength target
        | ArraySlice(target, start, length) ->
            let arrTargetState = { state with Current = target; Changed = false }
            let arrTargetState' = acceptReduction arrTargetState (partialEval arrTargetState)

            let sliceReduct = reduceBinaryNode arrTargetState'
                                (fun s l -> ArraySlice(arrTargetState'.Current, s, l)) start length
            let slice' = acceptReduction arrTargetState' sliceReduct
            { slice' with Changed = slice'.Changed || arrTargetState'.Changed }
        | Copy(arg) -> reduceUnaryNode state Copy arg
        | Match(expr, tuples) ->
            let reducedMatch = reduceUnaryNode state (fun e -> Match(e, tuples)) expr
            let match' = acceptReduction state reducedMatch

            match match'.Current.Expr with
            | Match(expr', tuples') ->
                let caseLabels, caseVars, caseBodies = tuples' |> List.unzip3
                let cases, casesState = reduceList caseBodies match'
                let cases', casesState' = if isReductionSafe casesState.Env then (cases, casesState)
                                          else (caseBodies, match')
                let tuples'' = List.zip3 caseLabels caseVars cases'
                let rebuiltNode = { match'.Current with Expr = Match(expr', tuples'') }
                let rebuiltState = { match' with Current = rebuiltNode
                                                 Changed = match'.Changed || casesState'.Changed }
                retryParentReduction (match'.Changed || casesState'.Changed) rebuiltState
            | _ -> reducedMatch
        | _ -> { state with Changed = false }

/// Reduce a node's single child and rebuild the parent node, retrying reduction if the child changed.
and internal reduceUnaryNode (state: OptResult<'E, 'T>) (rebuilder: Node<'E, 'T> -> Expr<'E, 'T>)
    (arg: Node<'E, 'T>) : OptResult<'E, 'T> =
    let argState = { state with Current = arg; Changed = false }
    let reducedArg = partialEval argState
    if isReductionSafe reducedArg.Env then
        let rebuiltParent = { state.Current with Expr = rebuilder reducedArg.Current }
        let rebuiltState = { reducedArg with Current = rebuiltParent }
        retryParentReduction reducedArg.Changed rebuiltState
    else
        { state with Fuel = reducedArg.Fuel; Changed = false }

/// Reduce a node's two children and rebuild the parent node, retrying reduction if either child changed.
and internal reduceBinaryNode (state: OptResult<'E, 'T>)
    (rebuilder: Node<'E, 'T> -> Node<'E, 'T> -> Expr<'E, 'T>)
    (lhs: Node<'E, 'T>) (rhs: Node<'E, 'T>) : OptResult<'E, 'T> =
    let lhsState = { state with Current = lhs; Changed = false }
    let lhsState' = acceptReduction lhsState (partialEval lhsState)

    let rhsState = { lhsState' with Current = rhs; Changed = false }
    let rhsState' = acceptReduction rhsState (partialEval rhsState)

    let childrenChanged = lhsState'.Changed || rhsState'.Changed
    let rebuiltParent = { state.Current with Expr = rebuilder lhsState'.Current rhsState'.Current }
    let rebuiltState = { rhsState' with Current = rebuiltParent; Changed = childrenChanged }
    retryParentReduction childrenChanged rebuiltState

/// Reduce a list of nodes and return the rebuilt list, the final environment, remaining fuel,
/// and whether any child changed. No parent reduction is attempted here; the caller handles that.
and internal reduceList (nodes: List<Node<'E, 'T>>) (state: OptResult<'E, 'T>)
    : List<Node<'E, 'T>> * OptResult<'E, 'T> =
    if state.Fuel <= 0 then nodes, { state with Changed = false }
    else
        let loop (accNodes, accState) node =
            let elemState = { Current = node; Env = accState.Env
                              Fuel = accState.Fuel; Changed = false }
            let result = acceptReduction elemState (partialEval elemState)
            (result.Current :: accNodes, { result with Changed = accState.Changed || result.Changed })

        let nodes', state' = List.fold loop ([], { state with Changed = false }) nodes
        List.rev nodes', state'

/// Retry reduction at a rebuilt parent only if a child actually changed.
/// If the parent reduces, resume the full traversal on its reduct; if it is
/// still stuck, return it without revisiting the same children.
and internal retryParentReduction (childrenChanged: bool)
    (state: OptResult<'E, 'T>): OptResult<'E, 'T> =
    if not childrenChanged || state.Fuel <= 0 then { state with Changed = false }
    else
        // If the parent node contains a loop, we need to be careful about unrolling it.
        if containsLoop state.Current then
            // Avoid unrolling potentially dynamic loops, which may lead to partial simulation.
            { state with Changed = childrenChanged }
        else
            // Guaranteed to change, otherwise it does not reduce and produces None.
            match Interpreter.reduce state.Env state.Current with
            | Some(env', reduced) when isReductionSafe env' ->
                let reducedState = { Current = reduced; Env = env'
                                     Fuel = state.Fuel - 1; Changed = true }
                let optResult = partialEval reducedState
                acceptReduction reducedState { optResult with Changed = childrenChanged }
            | _ ->
                { state with Changed = false }

and internal residualizeLoop (node: Node<'E, 'T>) (cond: Node<'E, 'T>) (body: Node<'E, 'T>)
    (rebuilder) (state: OptResult<'E, 'T>): OptResult<'E, 'T> =
    // Perform partial reductions in immutable environment to avoid substituting
    // mutable values into the residual condition of the loop.
    let analysisEnv = { state.Env with Mutables = Map.empty }

    let condState = { state with Env = analysisEnv; Current = cond; Changed = false }
    let cond' = acceptReduction condState (partialEval condState)

    let bodyState = { cond' with Env = analysisEnv; Current = body; Changed = false }
    let body' = acceptReduction bodyState (partialEval bodyState)

    let residualLoop = { node with Expr = rebuilder cond'.Current body'.Current }
    { Current = residualLoop; Env = analysisEnv; Fuel = body'.Fuel
      Changed = cond'.Changed || body'.Changed }

/// Attempt to unroll a loop if it is safe to do so, returning None if simulation to loop exit is not possible.
and internal tryUnrollWhile (original: OptResult<'E, 'T>) (condition: Node<'E, 'T>)
    (body: Node<'E, 'T>): OptResult<'E, 'T> option * int =
    let rec loop candidate =
        let bodyEffects = classifyLoopEffects candidate.Env body
        let condPurity = isPureLoop condition candidate.Env
        if candidate.Fuel <= 0 || not condPurity || bodyEffects = UnmodeledEffects
        then None, candidate.Fuel
        else
            // Explicitly charge fuel for the condition check.
            let condState = { candidate with Current = condition; Changed = false
                                             Fuel = candidate.Fuel - 1 }
            let cond' = acceptReduction condState (partialEval condState)

            match cond'.Current.Expr with
            | BoolVal true when isReductionSafe cond'.Env ->
                let bodyState = { cond' with Current = body; Changed = false }
                let body' = acceptReduction bodyState (partialEval bodyState)

                if isStaticCandidate body' then
                    // The environment carries the tracked local writes to the next iteration.
                    loop { body' with Current = original.Current; Changed = false }
                else
                    None, body'.Fuel
            | BoolVal false when isReductionSafe cond'.Env ->
                let rebuilt = { original.Current with Expr = UnitVal }
                Some { cond' with Current = rebuilt; Changed = true }, cond'.Fuel
            | _ -> None, cond'.Fuel
    loop original

and internal tryUnrollDoWhile (original: OptResult<'E, 'T>) (condition: Node<'E, 'T>)
    (body: Node<'E, 'T>): OptResult<'E, 'T> option * int =
    let rec loop candidate =
        let loopEffects = classifyLoopEffects candidate.Env body
        let condPurity = isPureLoop condition candidate.Env
        if candidate.Fuel <= 0 || loopEffects = UnmodeledEffects || not condPurity
        then None, candidate.Fuel
        else
            // Explicitly charge fuel for the bare minimum body execution.
            let bodyState = { candidate with Current = body; Changed = false }
            let body' = acceptReduction bodyState (partialEval bodyState)

            if isStaticCandidate body' then
                let condState = { body' with Current = condition; Changed = false
                                             Fuel = body'.Fuel - 1 }
                let cond' = acceptReduction condState (partialEval condState)

                match cond'.Current.Expr with
                | BoolVal true when isReductionSafe cond'.Env ->
                    // Keep unrolled Env and Fuel for next iteration, but unravel
                    // from original condition node in the loop.
                    loop { cond' with Current = original.Current; Changed = false }
                | BoolVal false when isReductionSafe cond'.Env ->
                    Some body', cond'.Fuel
                | _ -> None, cond'.Fuel
            else
                None, body'.Fuel
    loop original


/// Optimize the given typed AST by performing partial evaluation.
let optimize (typedAst: Node<'E, 'T>): Node<'E, 'T> =
    let env = INITIAL_ENV
    let startState = { Current = typedAst; Env = env;
                       Fuel = OPTIMIZATION_FUEL; Changed = false }
    let result = partialEval startState
    Log.debug $"Partial evaluated AST: {PrettyPrinter.prettyPrint result.Current} {result.Env}"
    Log.debug $"Partial evaluation optimization completed with %d{result.Fuel} fuel remaining."
    result.Current
