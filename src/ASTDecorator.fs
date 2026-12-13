module ASTDecorator

open AST
open ParserConfig

let mapChildren (f: Node<'E, 'T> -> Node<'E, 'T>) (node: Node<'E, 'T>): Node<'E, 'T> =
    let withExpr expr = { node with Expr = expr }
    match node.Expr with
    // Leaves (no child AST nodes)
    | UnitVal | BoolVal _ | IntVal _ | FloatVal _ | StringVal _
    | Var _ | ReadInt | ReadFloat | Pointer _ -> node

    // Unary nodes (one child AST node)
    | Sqrt arg                   -> withExpr (Sqrt(f arg))
    | Not arg                    -> withExpr (Not(f arg))
    | Print arg                  -> withExpr (Print(f arg))
    | PrintLn arg                -> withExpr (PrintLn(f arg))
    | Ascription(tpe, trg)      -> withExpr (Ascription(tpe, f trg))
    | Assertion arg              -> withExpr (Assertion(f arg))
    | Type(name, def, scp)       -> withExpr (Type(name, def, f scp))
    | Lambda(args, body)         -> withExpr (Lambda(args, f body))
    | FieldSelect(target, field) -> withExpr (FieldSelect(f target, field))
    | ArrayLength target         -> withExpr (ArrayLength(f target))
    | Copy arg                   -> withExpr (Copy(f arg))
    | UnionCons(label, expr)     -> withExpr (UnionCons(label, f expr))

    // Binary nodes (two child AST nodes)
    | Add(lhs, rhs)         -> withExpr (Add(f lhs, f rhs))
    | Sub(lhs, rhs)         -> withExpr (Sub(f lhs, f rhs))
    | Mult(lhs, rhs)        -> withExpr (Mult(f lhs, f rhs))
    | Div(lhs, rhs)         -> withExpr (Div(f lhs, f rhs))
    | Mod(lhs, rhs)         -> withExpr (Mod(f lhs, f rhs))
    | Min(lhs, rhs)         -> withExpr (Min(f lhs, f rhs))
    | Max(lhs, rhs)         -> withExpr (Max(f lhs, f rhs))
    | And(lhs, rhs)         -> withExpr (And(f lhs, f rhs))
    | Or(lhs, rhs)          -> withExpr (Or(f lhs, f rhs))
    | Eq(lhs, rhs)          -> withExpr (Eq(f lhs, f rhs))
    | Less(lhs, rhs)        -> withExpr (Less(f lhs, f rhs))
    | Greater(lhs, rhs)     -> withExpr (Greater(f lhs, f rhs))
    | LessEq(lhs, rhs)      -> withExpr (LessEq(f lhs, f rhs))
    | GreaterEq(lhs, rhs)   -> withExpr (GreaterEq(f lhs, f rhs))
    | Assign(target, expr)  -> withExpr (Assign(f target, f expr))
    | While(cond, body)     -> withExpr (While(f cond, f body))
    | DoWhile(body, cond)   -> withExpr (DoWhile(f body, f cond))
    | ArrayCons(length, init)   -> withExpr (ArrayCons(f length, f init))
    | ArrayElem(target, index)  -> withExpr (ArrayElem(f target, f index))
    | Let(name, init, scope)            -> withExpr (Let(name, f init, f scope))
    | LetT(name, tpe, init, scope)      -> withExpr (LetT(name, tpe, f init, f scope))
    | LetRec(name, tpe, init, scope)    -> withExpr (LetRec(name, tpe, f init, f scope))
    | LetMut(name, init, scope)         -> withExpr (LetMut(name, f init, f scope))

    // Ternary nodes (three child AST nodes)
    | If(condition, ifTrue, ifFalse)       -> withExpr (If(f condition, f ifTrue, f ifFalse))
    | ArraySlice(target, startIdx, endIdx) -> withExpr (ArraySlice(f target, f startIdx, f endIdx))

    // Collections
    | Seq nodes ->
        withExpr (Seq(List.map f nodes))
    | Application(expr, args) ->
        withExpr (Application(f expr, List.map f args))
    | StructCons fields ->
        withExpr (StructCons(List.map (fun (name, expr) -> (name, f expr)) fields))
    | Match(expr, cases) ->
        withExpr (Match(f expr, List.map (fun (lbl, var, body) -> (lbl, var, f body)) cases))


/// Decorate an assertion node with additional diagnostic information for debugging purposes.
let decorateAssertion (node: Node<'E,'T>): Node<'E, 'T> =
  match node.Expr with
  | Assertion(arg) when not ParserOption.Succinct ->
    /// Get the last nested expression (last Seq or Let scope)
    /// since it is the expression which effectively decides on the assertion failure
    let rec getKeyNodeFolder (node: Node<'E,'T>) =
      match node.Expr with
      | Seq(nodes) ->
        getKeyNodeFolder nodes[nodes.Length - 1]
      | Let(_, _, scope)
      | LetT(_, _, _, scope)
      | LetMut(_, _, scope)
      | LetRec(_, _, _, scope) ->
        getKeyNodeFolder scope
      | _ -> ref node

    let keyNodeRef = getKeyNodeFolder arg
    let mutable keyNode = keyNodeRef.Value

    /// Get free variables in the keyNode
    /// Having keyNode as an argument we ensure that the nested variable declarations
    /// will be included in the printout if they were referenced in the key assertion calculation
    let fvList = Map.toList (ASTUtil.freeVarsMap keyNode)

    /// Create print nodes for each free variable
    let printVarNodes =
      fvList |> List.collect (fun (varName, varNode) ->
      [{ node with Expr = Print({ node with Expr = StringVal($"{varName} = ") }) };
      { node with Expr = PrintLn({ node with Expr = varNode.Expr }) }])

    /// Prepare code snippet to be shown
    let snippet = SourceRepository.repository.GetSnippet(
      node.Pos,
      keyNode.Pos,
      true,
      true,
      true)

    let posInfo =
      match snippet with
      | Some strArr ->
        $"Assertion error @ {node.Pos.FileName}:{node.Pos.LineStart}:{node.Pos.ColStart}", strArr
      | None ->
        $"Assertion failed: <no source available>", []
    let msgArr = List.concat [
      [""]
      ["***********************"]
      [fst posInfo]
      ["-----------------------"]
      (snd posInfo)
      ["-----------------------"]
      ["Relevant variables:"]]

    /// Create header node with source code and location information
    let msgArrAst =
      List.map (fun el -> { node with Expr = PrintLn({ node with Expr = StringVal el }) }) msgArr

    // Annotate the key node with the printout
    let decoration =
      If(keyNode,
        { keyNode with Expr = UnitVal },
        { node with Expr =
                    Seq( msgArrAst @ printVarNodes @
                      [{ node with Expr = PrintLn(
                                   { node with Expr = StringVal "***********************" }) }] @
                      [{ keyNode with Expr = Assertion({ keyNode with Expr = BoolVal false }) }]) })

    // Replace keyNode with the decorated one
    ASTUtil.substExprByRef arg decoration keyNodeRef
  | _ when ParserOption.Succinct ->
    // If the succinct mode is enabled, we just return the assertion node
    node
  | _ ->
    invalidOp $"Fatal error: Assertion expected, but found {node.Expr}"


/// Post-order traversal: decorate children first, then rewrite Assertion nodes
let rec internal decorateAssertions (node: Node<'E, 'T>): Node<'E, 'T> =
    if ParserOption.Succinct then node
    else
        let node' = mapChildren decorateAssertions node
        match node'.Expr with
        | Assertion _ -> decorateAssertion node'
        | _ -> node'


let private mk (template: Node<'E, 'T>) (expr: Expr<'E, 'T>) : Node<'E, 'T> =
    { template with Expr = expr }


let private mkSegFaultError (idxVar: Node<'E, 'T>) (node: Node<'E, 'T>) : Node<'E, 'T> =
    let msg = $"SEGFAULT [{idxVar.Pos.FileName}:{idxVar.Pos.LineStart}:{idxVar.Pos.ColStart}]: Array index out of bounds with value: "
    let printMsgNode = mk node (Print({ node with Expr = StringVal msg }))
    let printIdxNode = mk node (PrintLn(idxVar))
    let killNode = mk node (Assertion({ node with Expr = BoolVal false }))
    mk node (Seq([printMsgNode; printIdxNode; killNode]))


let private mkInvalidSliceError (startVar: Node<'E, 'T>) (endVar: Node<'E, 'T>)
                                (node: Node<'E, 'T>) : Node<'E, 'T> =
    let msg = $"Invalid Slice [{startVar.Pos.FileName}:{startVar.Pos.LineStart}:{startVar.Pos.ColStart}]: Start index is higher than end index of slice: "
    let printMsgNode = mk node (Print({ node with Expr = StringVal msg }))
    let printStartNode = mk node (PrintLn(startVar))
    let printEndNode = mk node (PrintLn(endVar))
    let killNode = mk node (Assertion({ node with Expr = BoolVal false }))
    mk node (Seq([printMsgNode; printStartNode; printEndNode; killNode]))


let private mkInvalidLengthError (lenVar: Node<'E, 'T>) (node: Node<'E, 'T>) : Node<'E, 'T> =
    let msg = $"Invalid Array Length [{lenVar.Pos.FileName}:{lenVar.Pos.LineStart}:{lenVar.Pos.ColStart}]: Array length must be positive, got: "
    let printMsgNode = mk node (Print({ node with Expr = StringVal msg }))
    let printLenNode = mk node (PrintLn(lenVar))
    let killNode = mk node (Assertion({ node with Expr = BoolVal false }))
    mk node (Seq([printMsgNode; printLenNode; killNode]))


/// Create a length check node for an array constructor, which checks that the length is positive.
let mkLengthCheck (lenVar: Node<'E, 'T>) (node: Node<'E, 'T>) : Node<'E, 'T> =
    let predicate = mk node (Greater(lenVar, { node with Expr = IntVal 0 }))
    if ParserOption.Succinct then
        mk node (Assertion(predicate))
    else
        let errorNode = mkInvalidLengthError lenVar node
        mk node (If(predicate, { node with Expr = UnitVal }, errorNode))


/// Create an index check node for an array element access, which checks that the index is
/// non-negative and within the bounds of the array.
let mkIndexBoundsCheck (arrVar: Node<'E, 'T>) (idxVar: Node<'E, 'T>)
                       (node: Node<'E, 'T>) : Node<'E, 'T> =
    let nonNegPred = mk node (GreaterEq(idxVar, { node with Expr = IntVal 0 }))
    let inUpper = mk node (Less(idxVar, mk node (ArrayLength(arrVar))))
    if ParserOption.Succinct then
        mk node (Assertion(mk node (And(nonNegPred, inUpper))))
    else
        let errorNode = mkSegFaultError idxVar node
        mk node (If(mk node (And(nonNegPred, inUpper)), { node with Expr = UnitVal }, errorNode))


/// Create a bounds check node for an array slice, which checks that the start index is
/// non-negative, the end index is within the bounds of the array, and the start index
/// is less than or equal to the end index for valid slicing.
let mkSliceBoundsCheck (arrVar: Node<'E, 'T>) (startVar: Node<'E, 'T>) (endVar: Node<'E, 'T>)
                       (node: Node<'E, 'T>) : Node<'E, 'T> =
    let startNonNeg = mk node (GreaterEq(startVar, { node with Expr = IntVal 0 }))
    let endInUpper = mk node (Less(endVar, mk node (ArrayLength(arrVar))))
    let validOrder = mk node (LessEq(startVar, endVar))
    if ParserOption.Succinct then
        let condition = mk node (And(mk node (And(startNonNeg, endInUpper)), validOrder))
        mk node (Assertion(condition))
    else
        let sliceSplit = mk node (If(validOrder, { node with Expr = UnitVal },
                                     mkInvalidSliceError startVar endVar node))
        let endSplit = mk node (If(endInUpper, sliceSplit,
                                     mkSegFaultError endVar node))
        mk node (If(startNonNeg, endSplit, mkSegFaultError startVar node))


let rec internal decorateArrayBounds (genSymbol: string -> string) (node: Node<'E, 'T>): Node<'E, 'T> =
    match node.Expr with
    | Assign({ Expr = ArrayElem(target, index)} as lhs, rhs) ->
        let decoratedTarget = decorateArrayBounds genSymbol target
        let decoratedIndex = decorateArrayBounds genSymbol index
        let decoratedRhs = decorateArrayBounds genSymbol rhs
        let arrSym = genSymbol "$arr"
        let idxSym = genSymbol "$idx"
        let arrVar = mk target (Var arrSym)
        let idxVar = mk index (Var idxSym)
        let newAssignment = mk node (Assign ({lhs with Expr = ArrayElem(arrVar, idxVar)}, decoratedRhs))
        let checkAssign = mk node (Seq[ mkIndexBoundsCheck arrVar idxVar node
                                        newAssignment ])
        mk node (Let(arrSym, decoratedTarget,
                     mk node (Let(idxSym, decoratedIndex, checkAssign))))
    | ArrayCons(length, init) ->
        let decoratedLength = decorateArrayBounds genSymbol length
        let decoratedInit = decorateArrayBounds genSymbol init
        let lenSym = genSymbol "$len"
        let lenVar = mk length (Var lenSym)
        let newArrayCons = mk node (ArrayCons(lenVar, decoratedInit))
        let checkLength = mk node (Seq[ mkLengthCheck lenVar node
                                        newArrayCons ])
        mk node (Let(lenSym, decoratedLength, checkLength))
    | ArrayElem(target, index) ->
        let decoratedTarget = decorateArrayBounds genSymbol target
        let decoratedIndex = decorateArrayBounds genSymbol index
        let arrSym = genSymbol "$arr"
        let idxSym = genSymbol "$idx"
        let arrVar = mk target (Var arrSym)
        let idxVar = mk index (Var idxSym)
        let newArrayElem = mk node (ArrayElem(arrVar, idxVar))
        let checkElem = mk node (Seq[ mkIndexBoundsCheck arrVar idxVar node
                                      newArrayElem ])
        mk node (Let(arrSym, decoratedTarget,
                     mk node (Let(idxSym, decoratedIndex, checkElem))))
    | ArraySlice(target, startIdx, endIdx) ->
        let decoratedTarget = decorateArrayBounds genSymbol target
        let decoratedStartIdx = decorateArrayBounds genSymbol startIdx
        let decoratedEndIdx = decorateArrayBounds genSymbol endIdx
        let arrSym = genSymbol "$arr"
        let startSym = genSymbol "$start"
        let endSym = genSymbol "$end"
        let arrVar = mk target (Var arrSym)
        let startVar = mk startIdx (Var startSym)
        let endVar = mk endIdx (Var endSym)
        let newArraySlice = mk node (ArraySlice(arrVar, startVar, endVar))
        let checkSlice = mk node (Seq[ mkSliceBoundsCheck arrVar startVar endVar node;
                                        newArraySlice ])
        mk node (Let(arrSym, decoratedTarget,
                     mk node (Let(startSym, decoratedStartIdx,
                                  mk node (Let(endSym, decoratedEndIdx, checkSlice))))))
    | _ ->
        mapChildren (decorateArrayBounds genSymbol) node


/// Post-parse transformation that decorates untyped AST with diagnostics & runtime checks.
let decorate (genSymbol: string -> string) (ast: UntypedAST): UntypedAST =
    ast
    |> decorateAssertions
    // |> decorateArrayBounds genSymbol
