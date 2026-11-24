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
    if state.Fuel <= 0 then state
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
        // Guaranteed to change, otherwise it does not reduce and produces None.
        match Interpreter.reduce state.Env state.Current with
        | Some(env', reduced) when isReductionSafe env' ->
            let reducedState = { Current = reduced; Env = env'
                                 Fuel = state.Fuel - 1; Changed = true }
            let optResult = partialEval reducedState
            acceptReduction reducedState { optResult with Changed = childrenChanged }
        | _ ->
            { state with Changed = false }

/// Optimize the given typed AST by performing partial evaluation.
let optimize (typedAst: Node<'E, 'T>): Node<'E, 'T> =
    let env = INITIAL_ENV
    let startState = { Current = typedAst; Env = env;
                       Fuel = OPTIMIZATION_FUEL; Changed = false }
    let result = partialEval startState
    Log.debug $"Partial evaluated AST: {PrettyPrinter.prettyPrint result.Current} {result.Env}"
    Log.debug $"Partial evaluation optimization completed with %d{result.Fuel} fuel remaining."
    result.Current
