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


/// Whether the runtime environment allows for mutable variables, which
/// cannot be naively and safely reduced with partial evaluation.
/// Negating it gives a simple (naive) way to ensure no mutable variables are included in the AST.
let internal admitsMutables (env: Interpreter.RuntimeEnv<'E, 'T>) =
    not (Map.isEmpty env.Mutables)


/// Whether the runtime environment has no I/O handlers and no heap allocations.
/// Simple (naive) way to ensure no pointer instances are included in the AST.
let internal isReductionSafe (env: Interpreter.RuntimeEnv<'E, 'T>) =
    (isPreservingIO env) && not (admitsPointer env) && not (admitsMutables env)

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
            if (isReductionSafe optResult.Env) then optResult
            else { state with Fuel = optResult.Fuel }

and internal partialEvalChildren (node: Node<'E, 'T>) (state: OptState<'E, 'T>) : OptResult<'E, 'T> =
    let env, fuel = state
    if fuel <= 0 then node, env, fuel, false
    else
        match node.Expr with
        | Var _ -> node, env, fuel, false
        | Add(lhs, rhs) -> reduceBinaryNode node state (fun l r -> Add(l, r)) lhs rhs
        | Sub(lhs, rhs) -> reduceBinaryNode node state (fun l r -> Sub(l, r)) lhs rhs
        | Mult(lhs, rhs) -> reduceBinaryNode node state (fun l r -> Mult(l, r)) lhs rhs
        | Div(lhs, rhs) -> reduceBinaryNode node state (fun l r -> Div(l, r)) lhs rhs
        | Mod(lhs, rhs) -> reduceBinaryNode node state (fun l r -> Mod(l, r)) lhs rhs
        | Min(lhs, rhs) -> reduceBinaryNode node state (fun l r -> Min(l, r)) lhs rhs
        | Max(lhs, rhs) -> reduceBinaryNode node state (fun l r -> Max(l, r)) lhs rhs
        | And(lhs, rhs) -> reduceBinaryNode node state (fun l r -> And(l, r)) lhs rhs
        | Or(lhs, rhs) -> reduceBinaryNode node state (fun l r -> Or(l, r)) lhs rhs
        | Eq(lhs, rhs) -> reduceBinaryNode node state (fun l r -> Eq(l, r)) lhs rhs
        | Less(lhs, rhs) -> reduceBinaryNode node state (fun l r -> Less(l, r)) lhs rhs
        | LessEq(lhs, rhs) -> reduceBinaryNode node state (fun l r -> LessEq(l, r)) lhs rhs
        | Greater(lhs, rhs) -> reduceBinaryNode node state (fun l r -> Greater(l, r)) lhs rhs
        | GreaterEq(lhs, rhs) -> reduceBinaryNode node state (fun l r -> GreaterEq(l, r)) lhs rhs
        | Not(arg) -> reduceUnaryNode node state Not arg
        | Sqrt(arg) -> reduceUnaryNode node state Sqrt arg
        | Print(arg) -> reduceUnaryNode node state Print arg
        | PrintLn(arg) -> reduceUnaryNode node state PrintLn arg
        | If(condition, ifTrue, ifFalse) ->
            let condition', env', fuel', conditionChanged = partialEval condition (env, fuel - 1)
            let condAccepted = isFreezingState env'
            let condition', env' = if condAccepted then (condition', env') else (condition, env)
            match condition'.Expr with
            | BoolVal true ->
                let result, env'', fuel'', _ = partialEval ifTrue (env', fuel' - 1)
                result, env'', fuel'', true
            | BoolVal false ->
                let result, env'', fuel'', _ = partialEval ifFalse (env', fuel' - 1)
                result, env'', fuel'', true
            | _ ->
                let ifTrue', env'', fuel'', trueChanged = partialEval ifTrue (env', fuel' - 1)
                let trueAccepted = isFreezingState env''
                let ifTrue', env'' = if trueAccepted then (ifTrue', env'') else (ifTrue, env')
                let ifFalse', env''', fuel''', falseChanged =
                    partialEval ifFalse (env'', fuel'' - 1)
                let falseAccepted = isFreezingState env'''
                let ifFalse', env''' = if falseAccepted then (ifFalse', env''') else (ifFalse, env'')
                let changed = conditionChanged && condAccepted ||
                              trueChanged && trueAccepted ||
                              falseChanged && falseAccepted
                let rebuilt = { node with Expr = If(condition', ifTrue', ifFalse') }
                retryParentReduction rebuilt (env''', fuel''' - 1) changed
        | Seq nodes ->
            let nodes', env', fuel', changed = reduceList nodes state
            let rebuilt = { node with Expr = Seq(nodes') }
            retryParentReduction rebuilt (env', fuel' - 1) changed
        | Type(name, def, scope) -> reduceUnaryNode node state (fun sc -> Type(name, def, sc)) scope
        | Ascription(tpe, arg) -> reduceUnaryNode node state (fun n -> Ascription(tpe, n)) arg
        | Assertion(arg) -> reduceUnaryNode node state Assertion arg
        | Let(name, init, scope) -> // Assumes a stuck reduction of the initializer
            let init', env1, fuel1, initChanged = partialEval init (env, fuel - 1)
            let acceptInit = isFreezingState env1
            let scope', env2, fuel2, scopeChanged = partialEval scope (env1, fuel1 - 1)
            let acceptScope = isFreezingState env2
            let init', env' = if acceptInit then (init', env1) else (init, env)
            let scope', env' = if acceptScope then (scope', env2) else (scope, env')
            let rebuilt = { node with Expr = Let(name, init', scope') }
            retryParentReduction rebuilt (env', fuel2 - 1) (initChanged && acceptInit ||
                                                            scopeChanged && acceptScope)
        | LetT(name, tpe, init, scope) -> // Assumes a stuck reduction of the initializer
            let init', env1, fuel1, initChanged = partialEval init (env, fuel - 1)
            let acceptInit = isFreezingState env1
            let scope', env2, fuel2, scopeChanged = partialEval scope (env1, fuel1 - 1)
            let acceptScope = isFreezingState env2
            let init', env' = if acceptInit then (init', env1) else (init, env)
            let scope', env' = if acceptScope then (scope', env2) else (scope, env')
            let rebuilt = { node with Expr = LetT(name, tpe, init', scope') }
            retryParentReduction rebuilt (env', fuel2 - 1) (initChanged && acceptInit ||
                                                            scopeChanged && acceptScope)
        | LetRec(name, tpe, init, scope) -> // Assumes a stuck reduction of the initializer
            let init', env1, fuel1, initChanged = partialEval init (env, fuel - 1)
            let acceptInit = isFreezingState env1
            let scope', env2, fuel2, scopeChanged = partialEval scope (env1, fuel1 - 1)
            let acceptScope = isFreezingState env2
            let init', env' = if acceptInit then (init', env1) else (init, env)
            let scope', env' = if acceptScope then (scope', env2) else (scope, env')
            let rebuilt = { node with Expr = LetRec(name, tpe, init', scope') }
            retryParentReduction rebuilt (env', fuel2 - 1) (initChanged && acceptInit ||
                                                            scopeChanged && acceptScope)
        | Lambda(args, body) -> reduceUnaryNode node state (fun b -> Lambda(args, b)) body
        | Application(func, args) ->
            let func', env', fuel', funcChanged = partialEval func (env, fuel - 1)
            let fnAccepted = isFreezingState env'
            let func', env' = if fnAccepted then (func', env') else (func, env)

            let args', env', fuel', argsChanged = reduceList args (env', fuel' - 1)
            let accepted = isFreezingState env'
            let rebuilt = { node with Expr = Application(func', args') }
            retryParentReduction rebuilt (env', fuel' - 1) (funcChanged && fnAccepted ||
                                                            argsChanged && accepted)
        | StructCons fields ->
            let fieldNames, fieldChildren = fields |> List.unzip
            let fieldsChildren', env', fuel', changed = reduceList fieldChildren state
            let accepted = isFreezingState env'
            let fieldsChildren', env' =
                if accepted then (fieldsChildren', env') else (fieldChildren, env)
            let fields' = List.zip fieldNames fieldsChildren'
            let rebuilt = { node with Expr = StructCons(fields') }
            retryParentReduction rebuilt (env', fuel' - 1) (changed && accepted)
        | FieldSelect(target, field) ->
            reduceUnaryNode node state (fun t -> FieldSelect(t, field)) target
        | UnionCons(label, cons) -> reduceUnaryNode node state (fun c -> UnionCons(label, c)) cons
        | ArrayCons(length, init) ->
            reduceBinaryNode node state (fun l i -> ArrayCons(l, i)) length init
        | ArrayElem(target, index) ->
            reduceBinaryNode node state (fun t i -> ArrayElem(t, i)) target index
        | ArrayLength target -> reduceUnaryNode node state ArrayLength target
        | ArraySlice(target, start, length) ->
            let target', env', fuel', arrChanged = partialEval target (env, fuel - 1)
            let accepted = isFreezingState env'
            let target', env' = if accepted then (target', env') else (target, env)

            let slice', env', fuel', sliceChanged =
                reduceBinaryNode node (env', fuel' - 1) (fun s l -> ArraySlice(target', s, l)) start length
            slice', env', fuel', (arrChanged && accepted) || sliceChanged
        | Copy(arg) -> reduceUnaryNode node state Copy arg
        | Match(expr, tuples) ->
            let match', env', fuel', changed =
                reduceUnaryNode node state (fun e -> Match(e, tuples)) expr
            let accepted = isFreezingState env'
            match match'.Expr with
            | Match(expr', tuples') when accepted ->
                let caseLabels, caseVars, caseBodies = tuples' |> List.unzip3
                let cases, env'', fuel'', tuplesChanged = reduceList caseBodies (env', fuel' - 1)
                let acceptedTuples = isFreezingState env''
                let cases, env'' =
                    if acceptedTuples then (cases, env'') else (caseBodies, env')
                let tuples'' = List.zip3 caseLabels caseVars cases
                let rebuilt = { match' with Expr = Match(expr', tuples'') }
                retryParentReduction rebuilt (env'', fuel'' - 1) (changed && accepted ||
                                                                  tuplesChanged && acceptedTuples)
            | _ -> match', env', fuel', changed
        | _ -> node, env, fuel, false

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
    let reducedLhs = partialEval lhsState
    let lhsState' = if isReductionSafe reducedLhs.Env then reducedLhs
                    else { lhsState with Fuel = reducedLhs.Fuel }

    let rhsState = { lhsState' with Current = rhs; Changed = false }
    let reducedRhs = partialEval rhsState
    let rhsState' = if isReductionSafe reducedRhs.Env then reducedRhs
                    else { rhsState with Fuel = reducedRhs.Fuel }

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
            let optResult = partialEval elemState
            let result = if isReductionSafe optResult.Env then optResult
                         else elemState
            (result.Current :: accNodes, { result with Fuel = optResult.Fuel
                                                       Changed = accState.Changed || result.Changed })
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
            if isReductionSafe optResult.Env then { optResult with Changed = childrenChanged }
            else reducedState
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
