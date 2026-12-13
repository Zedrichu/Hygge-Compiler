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

/// Post-parse transformation that decorates untyped AST with diagnostics & runtime checks.
let decorate (genSymbol: string -> string) (ast: UntypedAST): UntypedAST =
    ast
    |> decorateAssertions
