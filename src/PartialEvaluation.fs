// hyggec - The didactic compiler for the Hygge programming language.
// Copyright (C) 2026 Technical University of Denmark
// Author: Adrian Zvizdenco <s204683@dtu.dk>
// Released under the MIT license (see LICENSE.md for details)

/// Functions to perform partial evaluation optimisation on Hygge program ASTs.
module PartialEvaluation

open AST


[<Literal>]
let OPTIMIZATION_FUEL = 5000


/// Exploration mode for partial evaluation, which can be strict (no pointers allowed) or
/// pointer-tolerant (allowing pointer handling in the intermediates; no instances for compilation).
type internal ExplorationMode =
    | Strict
    | PointerTolerant


/// A checkpoint in partial evaluation, representing a reduced AST that is free of interpreter pointers.
type internal PointerFreeCheckpoint<'E, 'T> =
    private
    | PointerFreeCheckpoint of
        node: Node<'E, 'T> *
        env: Interpreter.RuntimeEnv<'E, 'T>
    member this.getNode() =
        let (PointerFreeCheckpoint(node, _)) = this
        node
    member this.getEnv() =
        let (PointerFreeCheckpoint(_, env)) = this
        env


type internal OptResult<'E, 'T> = {
    /// Current expression being explored, possibly containing interpreter pointers.
    Current: Node<'E, 'T>

    /// Current interpreter environment, used for further reductions.
    Env: Interpreter.RuntimeEnv<'E, 'T>

    /// Best pointer-free checkpoint so far in the backtracking exploration, i.e., the last safe
    /// reduction of the complete AST root that compiles no pointer instances.
    Checkpoint: PointerFreeCheckpoint<'E, 'T>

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
let rec internal isPureLoop (node: Node<'E, 'T>) =
    match node.Expr with
    | Var _ | BoolVal _ | IntVal _ | FloatVal _ | StringVal _ | UnitVal -> true
    | Add (lhs, rhs) | Sub (lhs, rhs) | Mult (lhs, rhs) | Div (lhs, rhs) | Mod (lhs, rhs)
    | Min (lhs, rhs) | Max (lhs, rhs) | And (lhs, rhs) | Or (lhs, rhs)
    | Eq(lhs, rhs) | Less(lhs, rhs) | LessEq(lhs, rhs) | Greater(lhs, rhs) | GreaterEq(lhs, rhs) ->
        isPureLoop lhs && isPureLoop rhs
    | Not arg | Sqrt arg | Ascription (_, arg) | Type (_, _, arg) -> isPureLoop arg
    | Seq nodes ->
        nodes |> List.forall (fun n -> isPureLoop n)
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
                                            && isPureLoop rhs ->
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
    | _ when isPureLoop node -> TrackedLocalWrites Set.empty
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


/// Whether the AST node contains an escaping assignment or function application that may mutate
/// outer variables or heap state. Writes to variables declared via a nested `LetMut` inside this
/// expression do not escape and are ignored (heap writes are still treated conservatively).
let internal mayMutateState (node: Node<'E, 'T>): bool =
    let rec check (localMutables: Set<string>) (n: Node<'E, 'T>): bool =
        match n.Expr with
        | Assign ({ Expr = Var name }, rhs) when Set.contains name localMutables ->
            check localMutables rhs
        | Assign _ | Application _ -> true
        | UnitVal | BoolVal _ | IntVal _ | FloatVal _ | StringVal _
        | Var _ | ReadInt | ReadFloat | Pointer _ | Lambda _ -> false
        | Sqrt arg | Not arg | Print arg | PrintLn arg | Ascription (_, arg)
        | Assertion arg | Type (_, _, arg) | FieldSelect (arg, _)
        | ArrayLength arg | Copy arg | UnionCons (_, arg) ->
            check localMutables arg
        | Add (l, r) | Sub (l, r) | Mult (l, r) | Div (l, r) | Mod (l, r)
        | Min (l, r) | Max (l, r) | And (l, r) | Or (l, r)
        | Eq (l, r) | Less (l, r) | LessEq (l, r) | Greater (l, r) | GreaterEq (l, r)
        | While (l, r) | DoWhile (l, r) | ArrayCons (l, r) | ArrayElem (l, r) ->
            check localMutables l || check localMutables r
        | LetMut (name, init, scope) ->
            check localMutables init || check (Set.add name localMutables) scope
        | Let (name, init, scope) | LetT (name, _, init, scope) | LetRec (name, _, init, scope) ->
            check localMutables init || check (Set.remove name localMutables) scope
        | If (c, t, e) | ArraySlice (c, t, e) ->
            check localMutables c || check localMutables t || check localMutables e
        | Seq nodes ->
            List.exists (check localMutables) nodes
        | StructCons fields ->
            List.exists (fun (_, e) -> check localMutables e) fields
        | Match (e, cases) ->
            check localMutables e
            || List.exists (fun (_, varName, body) -> check (Set.remove varName localMutables) body) cases
    check Set.empty node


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
let internal isReductionStrictSafe (env: Interpreter.RuntimeEnv<'E, 'T>) =
    (isPreservingIO env) && not (admitsPointer env)

/// Whether the runtime environment has no I/O handlers and no interpreter pointer instances that
/// cannot be safely compiled. Conservative check that allows for pointer exploration, but admits
/// side effects that may not be accounted for by the runtime environment.
let internal isReductionSafe (state: OptResult<'E, 'T>) =
    (isPreservingIO state.Env) && not (containsPointer state.Current)


/// Whether the current state is a static loop candidate that was safely simulated to a reduced value.
let internal isStaticCandidate (state: OptResult<'E, 'T>) =
    isReductionSafe state && isSimpleValue state.Current


/// Whether the AST node and any of its descendants are admissible for pointer exploration.
let rec isAdmissiblePointerCandidate (allowPointers: bool) (node: Node<'E, 'T>) =
    match node.Expr with
    | UnitVal | BoolVal _ | IntVal _ | FloatVal _ | StringVal _ | Var _ -> true
    | Pointer _ -> allowPointers
    | Add(l, r) | Sub(l, r) | Mult(l, r) | Div(l, r) | Mod(l, r)
    | Min(l, r) | Max(l, r) | And(l, r) | Or(l, r)
    | Eq(l, r) | Less(l, r) | LessEq(l, r) | Greater(l, r) | GreaterEq(l, r) ->
        isAdmissiblePointerCandidate allowPointers l &&
        isAdmissiblePointerCandidate allowPointers r
    | Not x | Sqrt x | Ascription (_, x) | Assertion x ->
        isAdmissiblePointerCandidate allowPointers x
    | Print arg | PrintLn arg -> isAdmissiblePointerCandidate allowPointers arg
    | Type (_, _, body) -> isAdmissiblePointerCandidate allowPointers body
    | LetT (_, _, init, scope) | LetMut (_, init, scope) | LetRec (_, _, init, scope)
    | Let (_, init, scope) -> isAdmissiblePointerCandidate allowPointers init &&
                              isAdmissiblePointerCandidate allowPointers scope
    | If (cond, ifTrue, ifFalse) -> isAdmissiblePointerCandidate allowPointers cond &&
                                    isAdmissiblePointerCandidate allowPointers ifTrue &&
                                    isAdmissiblePointerCandidate allowPointers ifFalse
    | Seq xs -> List.forall (isAdmissiblePointerCandidate allowPointers) xs
    | StructCons fields ->
        List.forall (fun(_, x) -> isAdmissiblePointerCandidate allowPointers x) fields
    | FieldSelect (target, _) | ArrayLength target -> // | Copy target ->
        isAdmissiblePointerCandidate allowPointers target
    | ArrayCons(length, init) -> isAdmissiblePointerCandidate allowPointers length &&
                                 isAdmissiblePointerCandidate allowPointers init
    | ArrayElem(target, index) -> isAdmissiblePointerCandidate allowPointers target &&
                                  isAdmissiblePointerCandidate allowPointers index
    | ArraySlice(target, start, length) -> isAdmissiblePointerCandidate allowPointers target &&
                                           isAdmissiblePointerCandidate allowPointers start &&
                                           isAdmissiblePointerCandidate allowPointers length
    | UnionCons(_, cons) -> isAdmissiblePointerCandidate allowPointers cons
    | Match(value, cases) ->
        isAdmissiblePointerCandidate allowPointers value &&
        List.forall (fun (_, _, body) -> isAdmissiblePointerCandidate allowPointers body) cases
    | ReadInt | ReadFloat -> true
    | Application(func, args) ->
        isAdmissiblePointerCandidate allowPointers func &&
        List.forall (isAdmissiblePointerCandidate allowPointers) args
    | Assign (target, expr) -> isAdmissiblePointerCandidate allowPointers target &&
                               isAdmissiblePointerCandidate allowPointers expr
    | _ -> false


/// Eligibility policy for entering a new, pointer-tolerant exploration path.
let internal mayStartPointerExploration (state: OptResult<'E, 'T>) =
    isReductionSafe state && Map.isEmpty state.Env.Mutables &&
    not (containsPointer state.Current) &&
    not (containsCapturedMutable state.Current) &&
    not (containsLoop state.Current) &&
    (isAdmissiblePointerCandidate false state.Current)


/// Eligibility policy for continuing a pointer-tolerant exploration path, which is more permissive
/// than the initial policy at the checkpoint boundary.
let internal mayContinuePointerExploration (state: OptResult<'E, 'T>) =
    isPreservingIO state.Env &&
    not (containsCapturedMutable state.Current) &&
    not (containsLoop state.Current) &&
    (isAdmissiblePointerCandidate true state.Current)



/// Attempt to create a pointer-free checkpoint of the current node and environment, with validation.
/// Ensures a checkpoint is only created when the node contains no pointers and the environment is
/// safe for reduction (no I/O handlers and no mutables), thus necessarily compilable.
let internal tryMakeCheckpoint node env =
    if containsPointer node ||
       not (isPreservingIO env) ||
       not (Map.isEmpty env.Mutables)
    then
        None
    else
        Some (PointerFreeCheckpoint(node, env))


/// Accept a reduction result if it is safe, otherwise fallback to the previous state with the remaining fuel.
let internal acceptReduction (mode: ExplorationMode) (fallback: OptResult<'E, 'T>)
                             (reduct: OptResult<'E, 'T>): OptResult<'E, 'T> =
    match mode with
    | Strict -> if isReductionStrictSafe reduct.Env then reduct
                else { fallback with Fuel = reduct.Fuel }
    | PointerTolerant -> if mayContinuePointerExploration reduct then reduct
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
let rec internal partialEval (mode: ExplorationMode)
                             (state: OptResult<'E, 'T>) : OptResult<'E, 'T> =
    let node, env, fuel = state.Current, state.Env, state.Fuel
    let capturedMutableGuard = containsCapturedMutable node
    if state.Fuel <= 0 || capturedMutableGuard then { state with Changed = false }
    else
        if mode = Strict && containsLoop node then
            // Avoid unrolling potentially dynamic loops, which may lead to partial simulation.
            let optResult = partialEvalChildren mode { state with Fuel = fuel - 1 }
            acceptReduction mode state optResult
        else
            // Guaranteed to change, otherwise it does not reduce and produces None.
            match Interpreter.reduce env node with
            | Some(env', reduced) when isReductionSafe { state with Env = env'
                                                                    Current = reduced } ->
                let reducedState = { state with Current = reduced; Env = env'
                                                Fuel = fuel - 1; Changed = true }
                partialEval mode reducedState
            | Some(env', reduced) when mode = PointerTolerant && mayContinuePointerExploration
                                         { state with Env = env'; Current = reduced } ->
                let reducedState = { state with Current = reduced; Env = env'
                                                Fuel = fuel - 1; Changed = true }
                reducedState
            | None when isSimpleValue node -> state
            | _ ->
                let optResult = partialEvalChildren mode { state with Fuel = fuel - 1 }
                acceptReduction mode state optResult

and internal partialEvalChildren (mode: ExplorationMode)
                                 (state: OptResult<'E, 'T>): OptResult<'E, 'T> =
    let node, env, fuel = state.Current, state.Env, state.Fuel
    let strictGuard state = (mode = Strict) && isReductionSafe state
    let tolerantGuard env = (mode = PointerTolerant) && isPreservingIO env
    if fuel <= 0 then { state with Changed = false }
    else
        match node.Expr with
        | Var _ -> { state with Current = node; Env = env; Fuel = fuel; Changed = false }
        | Add(lhs, rhs)         -> reduceBinaryNode mode state (fun l r -> Add(l, r)) lhs rhs
        | Sub(lhs, rhs)         -> reduceBinaryNode mode state (fun l r -> Sub(l, r)) lhs rhs
        | Mult(lhs, rhs)        -> reduceBinaryNode mode state (fun l r -> Mult(l, r)) lhs rhs
        | Div(lhs, rhs)         -> reduceBinaryNode mode state (fun l r -> Div(l, r)) lhs rhs
        | Mod(lhs, rhs)         -> reduceBinaryNode mode state (fun l r -> Mod(l, r)) lhs rhs
        | Min(lhs, rhs)         -> reduceBinaryNode mode state (fun l r -> Min(l, r)) lhs rhs
        | Max(lhs, rhs)         -> reduceBinaryNode mode state (fun l r -> Max(l, r)) lhs rhs
        | And(lhs, rhs)         -> reduceBinaryNode mode state (fun l r -> And(l, r)) lhs rhs
        | Or(lhs, rhs)          -> reduceBinaryNode mode state (fun l r -> Or(l, r)) lhs rhs
        | Eq(lhs, rhs)          -> reduceBinaryNode mode state (fun l r -> Eq(l, r)) lhs rhs
        | Less(lhs, rhs)        -> reduceBinaryNode mode state (fun l r -> Less(l, r)) lhs rhs
        | LessEq(lhs, rhs)      -> reduceBinaryNode mode state (fun l r -> LessEq(l, r)) lhs rhs
        | Greater(lhs, rhs)     -> reduceBinaryNode mode state (fun l r -> Greater(l, r)) lhs rhs
        | GreaterEq(lhs, rhs)   -> reduceBinaryNode mode state (fun l r -> GreaterEq(l, r)) lhs rhs
        | Not(arg)              -> reduceUnaryNode mode state Not arg
        | Sqrt(arg)             -> reduceUnaryNode mode state Sqrt arg
        | Print(arg)            -> reduceUnaryNode mode state Print arg
        | PrintLn(arg)          -> reduceUnaryNode mode state PrintLn arg
        | If(condition, ifTrue, ifFalse) ->
            let condState = { state with Current = condition; Changed = false }
            let condition' = acceptReduction mode condState (partialEval mode condState)
            match condition'.Current.Expr with
            | BoolVal true ->
                let ifTrueState = { condition' with Current = ifTrue; Changed = false }
                acceptReduction mode { ifTrueState with Changed = true } (partialEval mode ifTrueState)
            | BoolVal false ->
                let ifFalseState = { condition' with Current = ifFalse; Changed = false }
                acceptReduction mode { ifFalseState with Changed = true } (partialEval mode ifFalseState)
            | _ ->
                // If either unknown branch may mutate variables or heap state, evaluate both
                // branches in an immutable, pointer-free environment and invalidate mutable/heap
                // assumptions afterwards so writes are neither folded away nor observed as stale.
                let branchEnv =
                    if mayMutateState ifTrue || mayMutateState ifFalse then
                        { condition'.Env with Mutables = Map.empty
                                              Heap = Map.empty
                                              PtrInfo = Map.empty }
                    else
                        condition'.Env
                let ifTrueState = { condition' with Env = branchEnv; Current = ifTrue; Changed = false }
                let ifTrueState' = acceptReduction mode ifTrueState (partialEval mode ifTrueState)

                let ifFalseState = { ifTrueState' with Env = branchEnv; Current = ifFalse; Changed = false }
                let ifFalseState' = acceptReduction mode ifFalseState (partialEval mode ifFalseState)

                let changed = condition'.Changed || ifTrueState'.Changed || ifFalseState'.Changed
                let rebuilt = { node with Expr = If(condition'.Current,
                                                    ifTrueState'.Current,
                                                    ifFalseState'.Current) }
                let rebuiltState = { ifFalseState' with Env = branchEnv; Current = rebuilt; Changed = changed }
                retryParentReduction mode changed rebuiltState
        | Seq nodes ->
            let nodes', state' = reduceList true mode nodes state
            let nodes', state' = if strictGuard state' || tolerantGuard state'.Env
                                 then (nodes', state') else (nodes, { state with Fuel = state'.Fuel })

            let rebuilt = { node with Expr = Seq(nodes') }
            let rebuiltState = { state' with Current = rebuilt }
            retryParentReduction mode state'.Changed rebuiltState
        | Type(name, def, scope) ->
            reduceUnaryNode mode state (fun sc -> Type(name, def, sc)) scope
        | Ascription(tpe, arg) ->
            reduceUnaryNode mode state (fun n -> Ascription(tpe, n)) arg
        | Assertion(arg) ->
            reduceUnaryNode mode state Assertion arg
        | Let(name, init, scope) -> // Assumes a stuck reduction of the initializer
            let initState = { state with Current = init; Changed = false }
            let init' = acceptReduction mode initState (partialEval mode initState)

            let scopeState = { init' with Current = scope; Changed = false }
            let scope' = acceptReduction mode scopeState (partialEval mode scopeState)

            let rebuilt = { node with Expr = Let(name, init'.Current, scope'.Current) }
            let rebuiltState = { scope' with Current = rebuilt
                                             Changed = init'.Changed || scope'.Changed }
            retryParentReduction mode (init'.Changed || scope'.Changed) rebuiltState
        | LetT(name, tpe, init, scope) -> // Assumes a stuck reduction of the initializer
            let initState = { state with Current = init; Changed = false }
            let init' = acceptReduction mode initState (partialEval mode initState)

            let scopeState = { init' with Current = scope; Changed = false }
            let scope' = acceptReduction mode scopeState (partialEval mode scopeState)

            let rebuilt = { node with Expr = LetT(name, tpe, init'.Current, scope'.Current) }
            let rebuiltState = { scope' with Current = rebuilt
                                             Changed = init'.Changed || scope'.Changed }
            retryParentReduction mode (init'.Changed || scope'.Changed) rebuiltState
        | LetRec(name, tpe, init, scope) -> // Assumes a stuck reduction of the initializer
            let initState = { state with Current = init; Changed = false }
            let init' = acceptReduction mode initState (partialEval mode initState)

            let scopeState = { init' with Current = scope; Changed = false }
            let scope' = acceptReduction mode scopeState (partialEval mode scopeState)

            let rebuilt = { node with Expr = LetRec(name, tpe, init'.Current, scope'.Current) }
            let rebuiltState = { scope' with Current = rebuilt
                                             Changed = init'.Changed || scope'.Changed }
            retryParentReduction mode (init'.Changed || scope'.Changed) rebuiltState
        | LetMut(name, init, scope) -> // Assumes a stuck reduction of the initializer
            let initState = { state with Current = init; Changed = false }
            let init' = acceptReduction mode initState (partialEval mode initState)

            let prepEnv =
                match Interpreter.isValue init'.Current with
                | true -> { init'.Env with Mutables = Map.add name init'.Current init'.Env.Mutables }
                | false -> init'.Env

            let scopeState = { init' with Current = scope; Changed = false; Env = prepEnv }
            let scope' = acceptReduction mode scopeState (partialEval mode scopeState)

            let finalBindValue =
                Map.tryFind name scope'.Env.Mutables
                |> Option.defaultValue init'.Current

            let rebuilt =
                let absentBinderGuard = not (Set.contains name <| ASTUtil.freeVars scope'.Current) &&
                                        not (containsPointer scope'.Current)
                if absentBinderGuard then
                    // Remove dead mutable binding from the rebuilt node and continue with the body.
                    { node with Expr = scope'.Current.Expr }
                else
                    { node with Expr = LetMut(name, finalBindValue, scope'.Current) }
            // Restore the original mutable binding from the scope surrounding the mutable declaration.
            // If outer value bound value exists, restore it; otherwise remove the binding from the mutables map.
            let restoredBinding =
                match Map.tryFind name init'.Env.Mutables with
                | Some vl   -> scope'.Env.Mutables |> Map.add name vl
                | None      -> scope'.Env.Mutables |> Map.remove name
            let rebuiltState = { scope' with Current = rebuilt
                                             Env.Mutables = restoredBinding;
                                             Changed = init'.Changed || scope'.Changed }
            retryParentReduction mode (init'.Changed || scope'.Changed) rebuiltState
        | Assign(target, value) ->
            let target' =
                let targetState = { state with Current = target; Changed = false }
                match target.Expr with
                | Var _ -> targetState
                | ArrayElem(arr, index) ->
                    let arrTargetState = { targetState with Current = arr; Changed = false }
                    let arrTarget' = acceptReduction mode arrTargetState (partialEval mode arrTargetState)

                    let indexState = { arrTarget' with Current = index; Changed = false }
                    let index' = acceptReduction mode indexState (partialEval mode indexState)

                    let rebuiltTarget = { target with Expr = ArrayElem(arrTarget'.Current, index'.Current) }
                    { index' with Current = rebuiltTarget
                                  Changed = arrTarget'.Changed || index'.Changed }
                | FieldSelect(structTarget, field) ->
                    let structTargetState = { targetState with Current = structTarget; Changed = false }
                    let structTarget' = acceptReduction mode structTargetState (partialEval mode structTargetState)

                    let rebuiltTarget = { target with Expr = FieldSelect(structTarget'.Current, field) }
                    { structTarget' with Current = rebuiltTarget }
                | _ -> failwith "Invalid assignment target in partial evaluation optimisation."

            let valueState = { target' with Current = value; Changed = false }
            let value' = acceptReduction mode valueState (partialEval mode valueState)

            let rebuilt = { node with Expr = Assign(target'.Current, value'.Current) }
            let rebuiltState = { value' with Current = rebuilt
                                             Changed = target'.Changed || value'.Changed }
            retryParentReduction mode (target'.Changed || value'.Changed) rebuiltState

        | While(cond, body) ->
            // Speculatively unroll only when each iteration is statically simulatable. Avoid
            // unrolling potentially dynamic loops through the Interpreter reduction.
            let candidateState = { state with Current = node; Changed = false }
            match tryUnrollWhile candidateState cond body with
            | Some unrolled, _ -> unrolled
            | None, remFuel ->
                residualizeLoop mode node cond body
                                (fun c b -> While(c, b)) { state with Fuel = remFuel }
        | DoWhile(body, cond) ->
            // A do-while executes its body before testing the condition. Speculatively unroll only
            // when each iteration is statically simulatable, without the Interpreter reduction.
            let candidateState = { state with Current = node; Changed = false }
            match tryUnrollDoWhile candidateState cond body with
            | Some unrolled, _ -> unrolled
            | None, remFuel ->
                residualizeLoop mode node cond body
                                (fun c b -> DoWhile(b, c)) { state with Fuel = remFuel }

        | Lambda(args, body) -> reduceUnaryNode mode state (fun b -> Lambda(args, b)) body
        | Application(func, args) ->
            let funcState = { state with Current = func; Changed = false }
            let func' = acceptReduction mode funcState (partialEval mode funcState)

            let args', argsState = reduceList true mode args func'
            let args', argsState = if isReductionSafe argsState then (args', argsState)
                                   else (args, func')

            let rebuilt = { node with Expr = Application(func'.Current, args') }
            let rebuiltState = { argsState with Current = rebuilt
                                                Changed = func'.Changed || argsState.Changed }
            retryParentReduction mode (func'.Changed || argsState.Changed) rebuiltState

        | StructCons fields ->
            let fieldNames, fieldChildren = fields |> List.unzip
            let fieldsChildren', state' = reduceList true mode fieldChildren state
            let fieldsChildren', state' = if strictGuard state' || tolerantGuard state'.Env
                                          then (fieldsChildren', state') else (fieldChildren, state)

            let fields' = List.zip fieldNames fieldsChildren'
            let rebuilt = { node with Expr = StructCons(fields') }
            let rebuiltState = { state' with Current = rebuilt }
            retryParentReduction mode state'.Changed rebuiltState
        | FieldSelect(target, field) ->
            reduceUnaryNode mode state (fun t -> FieldSelect(t, field)) target
        | UnionCons(label, cons) ->
            reduceUnaryNode mode state (fun c -> UnionCons(label, c)) cons
        | ArrayCons(length, init) ->
            reduceBinaryNode mode state (fun l i -> ArrayCons(l, i)) length init
        | ArrayElem(target, index) ->
            reduceBinaryNode mode state (fun t i -> ArrayElem(t, i)) target index
        | ArrayLength target ->
            reduceUnaryNode mode state ArrayLength target
        | ArraySlice(target, start, length) ->
            let arrTargetState = { state with Current = target; Changed = false }
            let arrTargetState' = acceptReduction mode arrTargetState (partialEval mode arrTargetState)

            let sliceReduct = reduceBinaryNode mode arrTargetState'
                                (fun s l -> ArraySlice(arrTargetState'.Current, s, l)) start length
            let slice' = acceptReduction mode arrTargetState' sliceReduct
            { slice' with Changed = slice'.Changed || arrTargetState'.Changed }
        | Copy(arg) -> reduceUnaryNode mode state Copy arg
        | Match(expr, tuples) ->
            let reducedMatch = reduceUnaryNode mode state (fun e -> Match(e, tuples)) expr
            let match' = acceptReduction mode state reducedMatch

            match match'.Current.Expr with
            | Match(expr', tuples') ->
                let caseLabels, caseVars, caseBodies = tuples' |> List.unzip3
                // If any unknown match case may mutate variables or heap state, evaluate all
                // cases in an immutable, pointer-free environment and invalidate mutable/heap
                // assumptions afterwards so writes are neither folded away nor observed as stale.
                let branchEnv =
                    if List.exists mayMutateState caseBodies then
                        { match'.Env with Mutables = Map.empty
                                          Heap = Map.empty
                                          PtrInfo = Map.empty }
                    else
                        match'.Env
                let cases, casesState = reduceList false mode caseBodies { match' with Env = branchEnv }
                let cases', casesState' = if strictGuard casesState || tolerantGuard casesState.Env
                                          then (cases, casesState) else (caseBodies, { match' with Env = branchEnv })

                let tuples'' = List.zip3 caseLabels caseVars cases'
                let rebuiltNode = { match'.Current with Expr = Match(expr', tuples'') }
                let rebuiltState = { casesState' with Env = branchEnv
                                                      Current = rebuiltNode
                                                      Changed = match'.Changed || casesState'.Changed }
                retryParentReduction mode (match'.Changed || casesState'.Changed) rebuiltState
            | _ -> reducedMatch
        | _ -> { state with Changed = false }

/// Reduce a node's single child and rebuild the parent node, retrying reduction if the child changed.
and internal reduceUnaryNode (mode: ExplorationMode) (state: OptResult<'E, 'T>)
             (rebuilder: Node<'E, 'T> -> Expr<'E, 'T>) (arg: Node<'E, 'T>) : OptResult<'E, 'T> =
    let argState = { state with Current = arg; Changed = false }
    let reducedArg = partialEval mode argState
    let strictGuard state = (mode = Strict) && isReductionSafe state
    let tolerantGuard env = (mode = PointerTolerant) && isPreservingIO env

    if strictGuard reducedArg || tolerantGuard reducedArg.Env then
        let rebuiltParent = { state.Current with Expr = rebuilder reducedArg.Current }
        let rebuiltState = { reducedArg with Current = rebuiltParent }
        retryParentReduction mode reducedArg.Changed rebuiltState
    else
        { state with Fuel = reducedArg.Fuel; Changed = false }

/// Reduce a node's two children and rebuild the parent node, retrying reduction if either child changed.
and internal reduceBinaryNode (mode: ExplorationMode) (state: OptResult<'E, 'T>)
                              (rebuilder: Node<'E, 'T> -> Node<'E, 'T> -> Expr<'E, 'T>)
                              (lhs: Node<'E, 'T>) (rhs: Node<'E, 'T>) : OptResult<'E, 'T> =
    let lhsState = { state with Current = lhs; Changed = false }
    let lhsState' = acceptReduction mode lhsState (partialEval mode lhsState)

    let rhsState = { lhsState' with Current = rhs; Changed = false }
    let rhsState' = acceptReduction mode rhsState (partialEval mode rhsState)

    let childrenChanged = lhsState'.Changed || rhsState'.Changed
    let rebuiltParent = { state.Current with Expr = rebuilder lhsState'.Current rhsState'.Current }
    let rebuiltState = { rhsState' with Current = rebuiltParent; Changed = childrenChanged }
    retryParentReduction mode childrenChanged rebuiltState

/// Reduce a list of nodes and return the rebuilt list, the final environment, remaining fuel,
/// and whether any child changed. No parent reduction is attempted here; the caller handles that.
and internal reduceList (chainedEnv: bool) (mode: ExplorationMode) (nodes: List<Node<'E, 'T>>)
                        (state: OptResult<'E, 'T>): List<Node<'E, 'T>> * OptResult<'E, 'T> =
    if state.Fuel <= 0 then nodes, { state with Changed = false }
    else
        let loop (accNodes, accState) node =
            let elemState = { accState with Current = node; Changed = false }
            let result = acceptReduction mode elemState (partialEval mode elemState)
            let result = if chainedEnv then result else { result with Env = accState.Env }
            (result.Current :: accNodes, { result with Changed = accState.Changed || result.Changed })

        let nodes', state' = List.fold loop ([], { state with Changed = false }) nodes
        List.rev nodes', state'

/// Retry reduction at a rebuilt parent only if a child actually changed.
/// If the parent reduces, resume the full traversal on its reduct; if it is
/// still stuck, return it without revisiting the same children.
and internal retryParentReduction (mode: ExplorationMode) (childrenChanged: bool)
    (state: OptResult<'E, 'T>): OptResult<'E, 'T> =
    let capturedMutableGuard = containsCapturedMutable state.Current
    if not childrenChanged || state.Fuel <= 0 || capturedMutableGuard || mode = PointerTolerant
    then { state with Changed = false }
    else
        // If the parent node contains a loop, we need to be careful about unrolling it.
        if containsLoop state.Current then
            // Avoid unrolling potentially dynamic loops, which may lead to partial simulation.
            { state with Changed = childrenChanged }
        else
            // Guaranteed to change, otherwise it does not reduce and produces None.
            match Interpreter.reduce state.Env state.Current with
            | Some(env', reduced) when isReductionSafe { state with Env = env'
                                                                    Current = reduced } ->
                let reducedState = { state with Current = reduced; Env = env'
                                                Fuel = state.Fuel - 1; Changed = true }
                let optResult = partialEval mode reducedState
                acceptReduction mode reducedState { optResult with Changed = childrenChanged }
            | _ ->
                { state with Changed = false }

and internal residualizeLoop (mode: ExplorationMode) (node: Node<'E, 'T>) (cond: Node<'E, 'T>)
                             (body: Node<'E, 'T>) rebuilder
                             (state: OptResult<'E, 'T>): OptResult<'E, 'T> =
    // Perform partial reductions in an immutable, pointer-free environment to avoid substituting
    // mutable values or mutating heap state inside the residual loop.
    let analysisEnv = { state.Env with Mutables = Map.empty
                                       Heap = Map.empty
                                       PtrInfo = Map.empty }

    let condState = { state with Env = analysisEnv; Current = cond; Changed = false }
    let cond' = acceptReduction mode condState (partialEval mode condState)

    let bodyState = { cond' with Env = analysisEnv; Current = body; Changed = false }
    let body' = acceptReduction mode bodyState (partialEval mode bodyState)

    let residualLoop = { node with Expr = rebuilder cond'.Current body'.Current }
    { Current = residualLoop; Env = analysisEnv; Fuel = body'.Fuel
      Changed = cond'.Changed || body'.Changed; Checkpoint = state.Checkpoint }

/// Attempt to unroll a loop if it is safe to do so, returning None if simulation to loop exit is not possible.
and internal tryUnrollWhile (original: OptResult<'E, 'T>) (condition: Node<'E, 'T>)
    (body: Node<'E, 'T>): OptResult<'E, 'T> option * int =
    let rec loop candidate =
        let bodyEffects = classifyLoopEffects candidate.Env body
        let condPurity = isPureLoop condition
        if candidate.Fuel <= 0 || not condPurity || bodyEffects = UnmodeledEffects
        then None, candidate.Fuel
        else
            // Explicitly charge fuel for the condition check.
            let condState = { candidate with Current = condition; Changed = false
                                             Fuel = candidate.Fuel - 1 }
            let cond' = acceptReduction Strict condState (partialEval Strict condState)

            match cond'.Current.Expr with
            | BoolVal true when isReductionStrictSafe cond'.Env ->
                let bodyState = { cond' with Current = body; Changed = false }
                let body' = acceptReduction Strict bodyState (partialEval Strict bodyState)

                if isStaticCandidate body' then
                    // The environment carries the tracked local writes to the next iteration.
                    loop { body' with Current = original.Current; Changed = false }
                else
                    None, body'.Fuel
            | BoolVal false when isReductionStrictSafe cond'.Env ->
                let rebuilt = { original.Current with Expr = UnitVal }
                Some { cond' with Current = rebuilt; Changed = true }, cond'.Fuel
            | _ -> None, cond'.Fuel
    loop original

and internal tryUnrollDoWhile (original: OptResult<'E, 'T>) (condition: Node<'E, 'T>)
    (body: Node<'E, 'T>): OptResult<'E, 'T> option * int =
    let rec loop candidate =
        let loopEffects = classifyLoopEffects candidate.Env body
        let condPurity = isPureLoop condition
        if candidate.Fuel <= 0 || loopEffects = UnmodeledEffects || not condPurity
        then None, candidate.Fuel
        else
            // Explicitly charge fuel for the bare minimum body execution.
            let bodyState = { candidate with Current = body; Changed = false }
            let body' = acceptReduction Strict bodyState (partialEval Strict bodyState)

            if isStaticCandidate body' then
                let condState = { body' with Current = condition; Changed = false
                                             Fuel = body'.Fuel - 1 }
                let cond' = acceptReduction Strict condState (partialEval Strict condState)

                match cond'.Current.Expr with
                | BoolVal true when isReductionStrictSafe cond'.Env ->
                    // Keep unrolled Env and Fuel for next iteration, but unravel
                    // from original condition node in the loop.
                    loop { cond' with Current = original.Current; Changed = false }
                | BoolVal false when isReductionStrictSafe cond'.Env ->
                    Some body', cond'.Fuel
                | _ -> None, cond'.Fuel
            else
                None, body'.Fuel
    loop original


/// Explore the AST root with backtracking, allowing for pointer-tolerant
/// exploration of last known safe reduction.
let rec internal backtrackExplore (state: OptResult<'E, 'T>): OptResult<'E, 'T> =
    let bestReduct = state.Checkpoint
    if state.Fuel <= 0 || not (mayContinuePointerExploration state)
    then { state with Current = bestReduct.getNode(); Env = bestReduct.getEnv(); Changed = false }
    else
        let reduct = partialEval PointerTolerant state
        if reduct.Current = state.Current then { state with Current = bestReduct.getNode()
                                                            Env = bestReduct.getEnv(); Changed = false }
        else
            match tryMakeCheckpoint reduct.Current reduct.Env with
            | Some checkpoint -> let nextState = { reduct with Checkpoint = checkpoint }
                                 backtrackExplore nextState
            | None -> backtrackExplore reduct


/// Optimize the given typed AST by performing partial evaluation.
let optimize (typedAst: Node<'E, 'T>): Node<'E, 'T> =
    let sophisticated = true
    let env = INITIAL_ENV
    let checkStart = tryMakeCheckpoint typedAst env
    let startState = { Current = typedAst; Env = env; Checkpoint = checkStart.Value;
                       Fuel = OPTIMIZATION_FUEL; Changed = false }
    let strictExplored = partialEval Strict startState
    let strictCheckpoint = tryMakeCheckpoint strictExplored.Current strictExplored.Env
    let strictExplored' = { strictExplored with Checkpoint = strictCheckpoint.Value }
    let result =
        if sophisticated && mayStartPointerExploration strictExplored
        then backtrackExplore strictExplored' else strictExplored
    Log.debug $"Partial evaluated AST: {PrettyPrinter.prettyPrint result.Current} {result.Env}"
    Log.debug $"Partial evaluation optimization completed with %d{result.Fuel} fuel remaining."
    result.Current
