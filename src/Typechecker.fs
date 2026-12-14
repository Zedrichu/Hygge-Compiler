// hyggec - The didactic compiler for the Hygge programming language.
// Copyright (C) 2023 Technical University of Denmark
// Author: Alceste Scalas <alcsc@dtu.dk>
// Released under the MIT license (see LICENSE.md for details)

/// Type definitions and functions for type-checking an untyped Hygge AST, and
/// translating it into a typed AST.
module Typechecker

open AST
open FSharp.Text.Parsing.ParseHelpers
open Type


/// Representation of typing errors
type TypeErrors = list<Position * string>


/// A typing environment, with information used for typing a program expression.
type TypingEnv = {
    /// Mapping from the variables names in the current scope to their type.
    Vars: Map<string, Type>
    /// Mapping from type aliases in the current scope to their definition.
    TypeVars: Map<string, Type>
    /// Mutable variables in the current scope.
    Mutables: Set<string>
} with
    /// Return a compact and readable representation of the typing environment.
    override this.ToString(): string =
                 "{" + $"vars: %s{Util.formatMap this.Vars}; "
                     + $"types: %s{Util.formatMap this.TypeVars}"
                     + $"mutable vars: %s{Util.formatAsSet this.Mutables}"
                     + "}"


/// A type alias for a typed AST, where there is a typing environment and typing
/// information in each node.
type TypedAST = Node<TypingEnv, Type>


/// A type alias for a typed expression within a typed AST, where there is a
/// typing environment and typing information in each node.
type TypedExpr = Expr<TypingEnv, Type>


/// Result of a typing computation: a typed AST, or a list of errors with
/// positions.
type TypingResult = Result<TypedAST, TypeErrors>


exception LUBTypeError of TypeErrors


/// Auxiliary function that takes 2 Results, combines their Error contents into
/// a single Error instance, and returns it.  This function expects that at
/// least one of the two Results is an Error.
let internal mergeErrors (r1: Result<'A, TypeErrors>, r2: Result<'A, TypeErrors>): Result<'B, TypeErrors> =
    match (r1, r2) with
    | Ok _, Error(es) -> Error(es)
    | Error(es), Ok _ -> Error(es)
    | Error(es1), Error(es2) -> Error(es1 @ es2)
    | ok1, ok2 -> failwith $"BUG: expecting at least one Error, got %O{ok1}, %O{ok2}"


/// Retrieve a list of all errors from a list of results.
let internal collectErrors (rs: List<Result<'R, List<'E>>>): List<'E> =
    let getError (x: Result<'R, List<'E>>): List<'E> = match x with
                                                       | Ok _ -> []
                                                       | Error(es) -> es
    List.collect id (List.map getError rs)


/// Get an Ok value from a Result, and fail immediately if it is an Error.
let internal getOkValue (x: Result<'R,'E>): 'R =
    match x with
    | Ok(t) -> t
    | Error(es) -> failwith $"BUG: unexpected error: %O{es}"


/// Transform the given pretype into a full-fledged type, if possible, using the
/// given environment.  Return the resulting Type, or errors.
let rec internal resolvePretype (env: TypingEnv) (pt: PretypeNode): Result<Type, TypeErrors> =
    match pt.Pretype with
    | Pretype.TId(name) ->
        match (lookupTypeVar env name) with
        | Some(t) -> Ok(t)
        | None -> Error([(pt.Pos, $"reference to undefined type: %s{name}")])
    | Pretype.TFun(argPretypes, retPretype) ->
        /// Lambda argument types (possibly with errors)
        let argTypes = List.map (fun a -> resolvePretype env a) argPretypes
        /// Lambda return type, or error
        let returnType = resolvePretype env retPretype
        /// Errors occurred while resolving 'argPretypes' or 'retPretypes'
        let errors = collectErrors (argTypes @ [returnType])
        if not errors.IsEmpty then Error(errors)
        else
            let argTypes = List.map getOkValue argTypes
            let returnType = getOkValue returnType
            Ok(TFun(argTypes, returnType))
    | Pretype.TStruct(fields) ->
        /// Struct field names and pretypes
        let fieldNames, fieldPretypes, fieldMuts = List.unzip3 fields
        /// List of duplicate field names
        let dups = Util.duplicates fieldNames
        if not dups.IsEmpty then
            Error([(pt.Pos, $"duplicate field names in struct type: %s{Util.formatSeq dups}")])
        else
            /// List of field types (possibly with errors)
            let fieldTypes = List.map (fun a -> resolvePretype env a) fieldPretypes
            /// Errors occurred while resolving 'fieldPretypes'
            let errors = collectErrors fieldTypes
            if not errors.IsEmpty then Error(errors)
            else
                /// Type of each struct field
                let fieldTypes = List.map getOkValue fieldTypes
                let typedStruct = List.zip3 fieldNames fieldTypes fieldMuts
                Ok(TStruct(typedStruct))
    | Pretype.TArray(arrType) ->
        match (resolvePretype env arrType) with
        | Ok(t) -> Ok(TArray(t))
        | Error(es) -> Error(es)
    | Pretype.TUnion(cases) ->
        /// Union type labels and pretypes
        let caseLabels, casePretypes = List.unzip cases
        /// List of duplicate label names
        let dups = Util.duplicates caseLabels
        if not dups.IsEmpty then
            Error([(pt.Pos, $"duplicate label names in union type: %s{Util.formatSeq dups}")])
        else
            /// List of case types (possibly with errors)
            let caseTypes = List.map (fun a -> resolvePretype env a) casePretypes
            /// Errors occurred while resolving 'caseTypes'
            let errors = collectErrors caseTypes
            if not errors.IsEmpty then Error(errors)
            else
                /// Type of each union case
                let caseTypes = List.map getOkValue caseTypes
                Ok(TUnion(List.zip caseLabels caseTypes))

/// Resolve a type variable using the given typing environment: optionally
/// return the Type corresponding to variable 'name', or None if 'name' is not
/// defined in the given environment.
and internal lookupTypeVar (env: TypingEnv) (name: string): Option<Type> =
    // Mapping between type names and known basic types
    let btmap = Map (List.map (fun t -> (t.ToString(), t)) Type.basicTypes)
    match (btmap.TryFind name) with
    | Some(t) -> Some(t)
    | None ->
        // Let's check whether we are dealing with a type alias.  Note that we
        // do *not* recursively resolve the type alias with its definition
        match env.TypeVars.TryFind(name) with
        | Some _ -> Some(TVar(name))
        | None -> None


/// Expand the given type 't' according to the given typing 'env'ironment.  If
/// the given type is a type variable, perform a recursive look-up in the
/// environment, until its actual type definition (i.e. a type that is not just
/// a type variable) is reached and returned.  If the given type is not a type
/// variable, it is just returned immediately.
let rec expandType (env: TypingEnv) (t: Type): Type =
    match t with
    | TVar(name) ->
        // Recursive look-up. Crash immediately if 'name' is not in 'env'
        expandType  env env.TypeVars[name]
    | other -> other


/// Check whether 't1' is subtype of 't2' in the typing environment 'env' using subtyping assumptions.
/// The set of assumptions 'A' contains pairs of types (T, T') for which we assume T is a subtype of T'.
let rec isSubtypeWithAssumption (A: Set<Type * Type>) (env: TypingEnv) (t1: Type) (t2: Type): bool =
    match (t1, t2) with
    // <> [TSubA-Refl] rule: any type is a subtype of itself
    | t1, t2 when t1 = t2 -> true

    // <> [TSubA-Assume] rule: if (t1, t2) is in the set of assumptions A, then t1 is a subtype of t2
    | pair when Set.contains pair A -> true

    // <> [TSubA-Var-L] rule: handle case where t1 is a type variable
    | TVar(name), t2 ->
        // Introduce the current pair to assumptions to avoid infinite recursion
        let extA = Set.add (TVar(name), t2) A
        // Expand the type variable and subtype recursively, crash if type `name` is not defined
        isSubtypeWithAssumption extA env env.TypeVars[name] t2
    // <> [TSubA-Var-R] rule: handle case where t2 is a type variable
    | t1, TVar(name) ->
        // Introduce the current pair to assumptions to avoid infinite recursion
        let extA = Set.add (t1, TVar(name)) A
        // Expand the type variable and subtype recursively, crash if type `name` is not defined
        isSubtypeWithAssumption extA env t1 env.TypeVars[name]

    // <> [TSubA-Struct] rule: handle struct subtyping with assumptions
    | TStruct(fields1), TStruct(fields2) ->
        // A subtype struct must have at least the same fields of the supertype
        if fields1.Length < fields2.Length then false
        else
            /// First n fields of the subtype struct, where n is the number of
            /// fields of the supertype struct: we only check whether these
            /// fields are compatible (the subtype can have more fields)
            let fields1' = fields1[0..(fields2.Length-1)]
            let fieldNames1, fieldTypes1, fieldMutability1 = List.unzip3 fields1'
            let fieldNames2, fieldTypes2, fieldMutability2 = List.unzip3 fields2
            if (fieldNames1 <> fieldNames2) then false
            else
                // Check that all subtype fields are subtypes of supertype fields
                (List.forall2 (fun t1 t2 -> isSubtypeWithAssumption A env t1 t2)
                    fieldTypes1 fieldTypes2) &&
                // Check that all mutable fields in the supertype are also mutable in the subtype
                (List.forall2 (fun m1 m2 -> m1 || not m2) // mutable supertype implies mutability in subtype
                    fieldMutability1 fieldMutability2)

    // <> [T-SubA-Array] rule: handle array subtyping with assumptions
    | TArray(t1), TArray(t2) ->
        isSubtypeWithAssumption A env t1 t2

    // <> [T-SubA-Union] rule: handle union subtyping with assumptions
    | TUnion(cases1), TUnion(cases2) ->
        /// Labels of the subtype union
        let labels1, _ = List.unzip cases1
        /// Labels of the supertype union
        let labels2, _ = List.unzip cases2
        // A subtype union must have a subset of the labels of the supertype
        if not (Set.isSubset (Set(labels1)) (Set(labels2))) then false
        else
            // A label that appears in both the subtype and supertype unions
            // must have a subtyped argument in the subtype union
            let map1 = Map.ofList cases1
            let map2 = Map.ofList cases2
            List.forall (fun l -> isSubtypeWithAssumption A env map1[l] map2[l]) labels1

    // <> [T-Sub-Function] rule: handle function subtyping
    | TFun(args1, ret1), TFun(args2, ret2) ->
        if args1.Length <> args2.Length then false
        else
            // Check that the return type is a subtype of the other return type
            // (the "smaller" function is more restrictive in the type of value it returns)
            let retSubtype = isSubtypeWithAssumption A env ret1 ret2
            // All arguments of a supertype function must be subtypes of the subtype function
            // (the "smaller" function is more permissive in the types of arguments it accepts)
            let argsSubtype = List.forall2 (fun arg2 arg1 -> isSubtypeWithAssumption A env arg2 arg1) args2 args1
            retSubtype && argsSubtype

    | _, _ -> false

/// Check whether 't1' is subtype of 't2' in the typing environment 'env'.
and isSubtypeOf (env: TypingEnv) (t1: Type) (t2: Type): bool =
    // <> [TSub] rule: Use the subtyping judgment with assumptions starting with an empty set
    isSubtypeWithAssumption Set.empty env t1 t2


let unionLabelMerger (fn: TypingEnv -> Position -> Type -> Type -> Result<Type, TypeErrors>)
                     (env: TypingEnv) (pos: Position) (union1: List<string * Type>) (union2: List<string * Type>)
                     (iterator: List<string>) : List<Result<string * Type, TypeErrors>> =
    // Create maps of labels to types for each union
    let map1 = Map.ofList union1
    let map2 = Map.ofList union2

    // Helper function to merge labels from both unions: take LUB of types if exists in both, else the original type
    let merger (label: string): Result<string * Type, TypeErrors> =
        match (map1.TryFind label, map2.TryFind label) with
        | Some(t1), Some(t2) ->
            match (fn env pos t1 t2) with
            | Ok lubType ->
                // If the label is present in both unions, compute the LUB of the two types
                Ok(label, lubType)
            | Error errorValue -> Error errorValue
        | None, Some(t1)
        | Some(t1), None ->
            // If the label is present only in a single union, take its own type
            Ok(label, t1)
        | _ -> failwith "Error: label must exist in at least one union type"

    iterator |> List.map merger

let fieldMerger (fn: TypingEnv -> Position -> Type -> Type -> Result<Type, TypeErrors>)
                (env: TypingEnv) (pos: Position) (struct1: List<string * Type* bool>) (struct2: List<string * Type * bool>)
                (iterator: List<string>) : List<Result<string * Type * bool, TypeErrors>> =
    // Split fields into names, types and muts
    let names1, types1, muts1 = List.unzip3 struct1
    let names2, types2, muts2 = List.unzip3 struct2

    // Compute maps for easy lookup of names to types and mutability
    let nameMap1 = Map.ofList (List.zip names1 (List.zip types1 muts1))
    let nameMap2 = Map.ofList (List.zip names2 (List.zip types2 muts2))

    let fieldMerger (name:string) : Result<string * Type * bool, TypeErrors> =
        let type1, isMutable1 = nameMap1[name]
        let type2, isMutable2 = nameMap2[name]

        // Compute mutability of LUB field: supertype is mutable if both are mutable
        let lubMut = isMutable1 && isMutable2

        match fn env pos type1 type2 with
        | Ok(lubType) ->
            // If the LUB of the field types is successful, return the field name and LUB type
            Ok(name, lubType, lubMut)
        | Error(es) -> Error(es)

    iterator |> List.map fieldMerger


/// Compute the least upper bound (LUB) of two types - the most precise supertype of both.
let rec leastUpperBound (env: TypingEnv) (pos: Position) (t: Type) (tp: Type): Result<Type, TypeErrors> =
    match (t, tp) with
    | sub, super when isSubtypeOf env sub super -> Ok(super)
    | super, sub when isSubtypeOf env sub super -> Ok(super)

    | TUnion(cases1), TUnion(cases2) -> // <> LUB: union of all labelled cases
        // Merge the case labels from both union types - all unique labels
        let allLabels: Set<string> =
            Set.union (Set.ofList (List.map fst cases1)) (Set.ofList (List.map fst cases2))

        // Apply the merger function to all labels and collect the results
        let lubCases = allLabels
                       |> Set.toList
                       |> unionLabelMerger leastUpperBound env pos cases1 cases2

        let errors = collectErrors lubCases
        if errors.IsEmpty then
            Ok(TUnion(List.map getOkValue lubCases))
        else
            Error(errors)

    | TStruct(fields1), TStruct(fields2) -> // <> LUB: intersection of all fields, respecting order
        // Retrieve list of field names across the 2 structs
        let names1 = List.map (fun (name, _, _) -> name) fields1
        let names2 = List.map (fun (name, _, _) -> name) fields2

        // Intersection of field names
        let commonFieldNames: Set<string> = Set.intersect (Set.ofList names1) (Set.ofList names2)

        if Set.isEmpty commonFieldNames
        then // if no common fields exist, no LUB can be computed
            Error([(pos, $"cannot compute LUB of structs with no common fields: %O{t} and %O{tp}")])
        else
            let lubFields = commonFieldNames
                            |> Set.toList
                            |> fieldMerger leastUpperBound env pos fields1 fields2

            let errors = collectErrors lubFields
            if errors.IsEmpty then
                Ok(TStruct(List.map getOkValue lubFields))
            else
                Error(errors)

    | TArray(arr1), TArray(arr2) -> // <> LUB: array of LUB of element types
        match (leastUpperBound env pos arr1 arr2) with
        | Ok(lubType) ->
            // If the LUB of the array types is successful, return an array type with the LUB type
            Ok(TArray(lubType))
        | Error(es) -> Error(es)

    | TFun(args1, ret1), TFun(args2, ret2) when args1.Length = args2.Length ->
        // <> LUB: function with GLB of argument types and LUB of return types
        // For functions with same arity:
        // - Arguments are contravariant: GLB of argument types - the most precise subtype of both (+ specific)
        // - Return types are covariant: LUB of return types - the most precise supertype of both (+ general)

        let argLubs = List.map2 (greatestLowerBound env pos) args1 args2
        let retLub = leastUpperBound env pos ret1 ret2

        let errors = collectErrors (argLubs @ [retLub])
        if errors.IsEmpty then
            let lubArgs = List.map getOkValue argLubs
            let lubRet = getOkValue retLub
            Ok(TFun(lubArgs, lubRet))
        else
            Error(errors)
    | _ -> Error [(pos, $"cannot compute LUB of types %O{t} and %O{tp}")]

/// Compute the greatest lower bound (GLB) of two types - the most precise subtype of both.
and greatestLowerBound (env: TypingEnv) (pos: Position) (t1: Type) (t2: Type): Result<Type, TypeErrors> =
    match (t1, t2) with
    | sub, super when isSubtypeOf env sub super -> Ok(sub)
    | super, sub when isSubtypeOf env sub super -> Ok(sub)

    | TArray(arr1), TArray(arr2) -> // <> GLB: array of GLB of element types
        match (greatestLowerBound env pos arr1 arr2) with
        | Ok(glbType) ->
            // If the GLB of the array types is successful, return an array type with the GLB type
            Ok(TArray(glbType))
        | Error(es) -> Error(es)

    | TUnion(cases1), TUnion(cases2) -> // <> GLB: intersection of all labelled cases
        // Merge the case labels from both union types - all unique labels
        let commonLabels: Set<string> =
            Set.intersect (Set.ofList (List.map fst cases1)) (Set.ofList (List.map fst cases2))

        // Apply the merger function to all common labels and collect the results
        let glbCases = commonLabels
                       |> Set.toList
                       |> unionLabelMerger greatestLowerBound env pos cases1 cases2

        let errors = collectErrors glbCases
        if errors.IsEmpty then
            Ok(TUnion(List.map getOkValue glbCases))
        else
            Error(errors)

    | TStruct(fields1), TStruct(fields2) -> // <> GLB: union of all fields, respecting order
        // Retrieve list of field names across the 2 structs
        let names1 = List.map (fun (name, _, _) -> name) fields1
        let names2 = List.map (fun (name, _, _) -> name) fields2

        // Intersection of field names
        let allFieldNames: Set<string> = Set.intersect (Set.ofList names1) (Set.ofList names2)

        if Set.isEmpty allFieldNames
        then // if no common fields exist, no LUB can be computed
            Error([(pos, $"cannot compute LUB of structs with no common fields: %O{t1} and %O{t2}")])
        else
            let lubFields = allFieldNames
                            |> Set.toList
                            |> fieldMerger greatestLowerBound env pos fields1 fields2

            let errors = collectErrors lubFields
            if errors.IsEmpty then
                Ok(TStruct(List.map getOkValue lubFields))
            else
                Error(errors)

    | TFun(args1, ret1), TFun(args2, ret2) when args1.Length = args2.Length ->
        // <> GLB: function with LUB of argument types and GLB of return types
        // For functions with same arity:
        // - Arguments are contravariant: LUB of argument types - the most precise supertype of both (+ specific)
        // - Return types are covariant: GLB of return types - the most precise subtype of both (+ general)

        let argLubs = List.map2 (leastUpperBound env pos) args1 args2
        let retLub = greatestLowerBound env pos ret1 ret2

        let errors = collectErrors (argLubs @ [retLub])
        if errors.IsEmpty then
            let lubArgs = List.map getOkValue argLubs
            let lubRet = getOkValue retLub
            Ok(TFun(lubArgs, lubRet))
        else
            Error(errors)

    // For other combinations, GLB might not exist
    | _ -> Error([(pos, $"cannot compute GLB of types %O{t1} and %O{t2}")])

/// Perform type checking on an untyped AST, using the given typing environment.
/// Return a well-typed AST in case of success, or a sequence of error messages
/// in case of failure.
let rec internal typer (env: TypingEnv) (node: UntypedAST): TypingResult =
    match node.Expr with
    | UnitVal ->
        Ok { Pos = node.Pos; Env = env; Type = TUnit; Expr = UnitVal }
    | BoolVal(v) ->
        Ok { Pos = node.Pos; Env = env; Type = TBool; Expr = BoolVal(v) }
    | IntVal(v) ->
        Ok { Pos = node.Pos; Env = env; Type = TInt; Expr = IntVal(v) }
    | FloatVal(v) ->
        Ok { Pos = node.Pos; Env = env; Type = TFloat; Expr = FloatVal(v) }
    | StringVal(v) ->
        Ok { Pos = node.Pos; Env = env; Type = TString; Expr = StringVal(v) }

    | Var(name) ->
        match (env.Vars.TryFind name) with
        | Some(tpe) ->
            Ok { Pos = node.Pos; Env = env; Type = tpe; Expr = Var(name) }
        | None ->
            Error([(node.Pos, $"undefined variable: %s{name}")])

    | Add(lhs, rhs) ->
        match (binaryNumericalOpTyper "addition" node.Pos env lhs rhs) with
        | Ok(tpe, tlhs, trhs) ->
            Ok { Pos = node.Pos; Env = env; Type = tpe; Expr = Add(tlhs, trhs) }
        | Error(es) -> Error(es)

    | Sub(lhs, rhs) ->
        match (binaryNumericalOpTyper "subtraction" node.Pos env lhs rhs) with
        | Ok(tpe, tlhs, trhs) ->
            Ok { Pos = node.Pos; Env = env; Type = tpe; Expr = Sub(tlhs, trhs) }
        | Error(es) -> Error(es)

    | Mult(lhs, rhs) ->
        match (binaryNumericalOpTyper "multiplication" node.Pos env lhs rhs) with
        | Ok(tpe, tlhs, trhs) ->
            Ok { Pos = node.Pos; Env = env; Type = tpe; Expr = Mult(tlhs, trhs) }
        | Error(es) -> Error(es)

    | Div(lhs, rhs) ->
        match (binaryNumericalOpTyper "division" node.Pos env lhs rhs) with
        | Ok(tpe, tlhs, trhs) ->
            Ok { Pos = node.Pos; Env = env; Type = tpe; Expr = Div(tlhs, trhs) }
        | Error(es) -> Error(es)

    | Mod(lhs, rhs) ->
        match (binaryNumericalOpTyper "modulo" node.Pos env lhs rhs) with
        | Ok(tpe, tlhs, trhs) when tpe = TInt ->
            Ok { Pos = node.Pos; Env = env; Type = tpe; Expr = Mod(tlhs, trhs) }
        | Ok(tpe, _, _) ->
             Error([(node.Pos, $"'mod' operator: expected type %O{TInt}, "
                              + $"found %O{tpe}")])
        | Error(es) -> Error(es)

    | Sqrt(arg) ->
        match (typer env arg) with
        | Ok(targ) when ((isSubtypeOf env targ.Type TFloat) || (isSubtypeOf env targ.Type TInt)) ->
            Ok { Pos = node.Pos; Env = env; Type = TFloat; Expr = Sqrt(targ) }
        | Ok(targ) ->
             Error([(node.Pos, $"'sqrt' operator: expected type %O{TFloat} or %O{TInt}, "
                              + $"found %O{targ.Type}")])
        | Error(es) -> Error(es)

    | Min(lhs,rhs) ->
        match (binaryNumericalOpTyper "minimize" node.Pos env lhs rhs) with
        | Ok(tpe, tlhs, trhs) ->
            Ok { Pos = node.Pos; Env = env; Type = tpe; Expr = Min(tlhs, trhs) }
        | Error(es) -> Error(es)

    | Max(lhs,rhs) ->
       match (binaryNumericalOpTyper "maximize" node.Pos env lhs rhs) with
       | Ok(tpe, tlhs, trhs) ->
            Ok { Pos = node.Pos; Env = env; Type = tpe; Expr = Max(tlhs, trhs) }
       | Error(es) -> Error(es)


    | And(lhs, rhs) ->
        match (binaryBooleanOpTyper "and" node.Pos env lhs rhs) with
        | Ok(tlhs, trhs) ->
            Ok { Pos = node.Pos; Env = env; Type = TBool; Expr = And(tlhs, trhs) }
        | Error(es) -> Error(es)

    | Or(lhs, rhs) ->
        match (binaryBooleanOpTyper "or" node.Pos env lhs rhs) with
        | Ok(tlhs, trhs) ->
            Ok { Pos = node.Pos; Env = env; Type = TBool; Expr = Or(tlhs, trhs) }
        | Error(es) -> Error(es)

    | Not(arg) ->
        match (typer env arg) with
        | Ok(targ) when (isSubtypeOf env targ.Type TBool) ->
            Ok { Pos = node.Pos; Env = env; Type = TBool; Expr = Not(targ) }
        | Ok(targ) ->
            Error([(node.Pos, $"logical 'not': expected argument of type %O{TBool}, "
                              + $"found %O{targ.Type}")])
        | Error(es) -> Error(es)

    | Eq(lhs, rhs) ->
        match (numericalRelationTyper "equal to" node.Pos env lhs rhs) with
        | Ok(tlhs, trhs) ->
            Ok { Pos = node.Pos; Env = env; Type = TBool; Expr = Eq(tlhs, trhs) }
        | Error(es) -> Error(es)

    | Less(lhs, rhs) ->
        match (numericalRelationTyper "less than" node.Pos env lhs rhs) with
        | Ok(tlhs, trhs) ->
            Ok { Pos = node.Pos; Env = env; Type = TBool; Expr = Less(tlhs, trhs) }
        | Error(es) -> Error(es)

    | Greater(lhs, rhs) ->
        match (numericalRelationTyper "greater than" node.Pos env lhs rhs) with
        | Ok(tlhs, trhs) ->
            Ok { Pos = node.Pos; Env = env; Type = TBool; Expr = Greater(tlhs, trhs) }
        | Error(es) -> Error(es)

    | LessEq(lhs, rhs) ->
        match (numericalRelationTyper "less than or equal" node.Pos env lhs rhs) with
        | Ok(tlhs, trhs) ->
            Ok { Pos = node.Pos; Env = env; Type = TBool; Expr = LessEq(tlhs, trhs) }
        | Error(es) -> Error(es)

    | GreaterEq(lhs, rhs) ->
        match (numericalRelationTyper "greater than or equal" node.Pos env lhs rhs) with
        | Ok(tlhs, trhs) ->
            Ok { Pos = node.Pos; Env = env; Type = TBool; Expr = GreaterEq(tlhs, trhs) }
        | Error(es) -> Error(es)

    | ReadInt ->
        Ok {Pos = node.Pos; Env = env; Type = TInt; Expr = ReadInt}

    | ReadFloat ->
        Ok {Pos = node.Pos; Env = env; Type = TFloat; Expr = ReadFloat}

    | Print(arg) ->
        match (printArgTyper "print" node.Pos env arg) with
        | Ok(targ) -> Ok {Pos = node.Pos; Env = env; Type = TUnit; Expr = Print(targ)}
        | Error(es) -> Error(es)

    | PrintLn(arg) ->
        match (printArgTyper "println" node.Pos env arg) with
        | Ok(targ) -> Ok {Pos = node.Pos; Env = env; Type = TUnit; Expr = PrintLn(targ)}
        | Error(es) -> Error(es)

    | If(cond, ifT, ifF) ->
        match (typer env cond) with
        | Ok(tcond) when (isSubtypeOf env tcond.Type TBool) ->
            match ((typer env ifT), (typer env ifF)) with
            | Ok(tifT), Ok(tifF) ->
                // Compute the LUB of the then and else result types
                match leastUpperBound env node.Pos tifT.Type tifF.Type with
                | Ok lubType ->
                    Ok { Pos = node.Pos; Env = env; Type = lubType
                         Expr = If(tcond, tifT, tifF) }
                | Error es ->
                    Error([node.Pos, $"mismatching `then` and `else` types: "
                                        + $"%O{tifT.Type} and %O{tifF.Type}"] @ es)
            | otherwise -> mergeErrors otherwise
        | Ok(tcond) ->
            Error([(cond.Pos, $"'if' condition: expected type %O{TBool}, "
                              + $"found %O{tcond.Type}")])
        | Error(es) -> Error(es)

    | Seq(nodes) ->
        // We type-check all nodes, then see whether there is any error
        let typingResults = List.map (fun n -> typer env n) nodes
        let errors = collectErrors typingResults
        if errors.IsEmpty then
            let typedNodes = List.map getOkValue typingResults
            let typing = match (List.tryLast typedNodes) with
                         | Some(n) -> n.Type // Take the typing of last node
                         | None -> TUnit // Empty sequence
            Ok {Pos = node.Pos; Env = env; Type = typing; Expr = Seq(typedNodes)}
        else Error(errors)

    | Type(name, def, scope) ->
        // List of known basic type identifiers
        let basicTypeNames = List.map string basicTypes
        if List.contains name basicTypeNames then
            Error([(node.Pos, $"cannot redefine basic type '%s{name}'")])
        else
            match def.Pretype with
            | Pretype.TId(tname) when tname = name ->
                // The type definition is something like:  type T = T
                Error([(node.Pos, $"invalid recursive definition for type %s{name}")])
            | _ ->
                // We disallow the redefinition of type aliases.  This avoids
                // tricky corner cases and simplifies the handling of typing
                // environments.
                match (lookupTypeVar env name) with
                | Some _ ->
                    Error([(node.Pos, $"type '%s{name}' is already defined")])
                | None ->
                    /// Extended typing environment where the type variable
                    /// being defined maps to 'unit' (although any other type
                    /// would work).  This allows for recursive type definitions
                    let env2 = {env with TypeVars = env.TypeVars.Add(name, TUnit)}
                    match (resolvePretype env2 def) with
                    | Ok(resDef) ->
                        /// Environment to type-check the 'scope' of the type
                        /// variable.  We add the new type variable to this
                        /// environment, mapped to the resolved type definition.
                        let scopeEnv =
                            {env with TypeVars = env.TypeVars.Add(name, resDef)}
                        match (typer scopeEnv scope) with
                        | Ok(tscope) ->
                            // We now need to check that the return type of the
                            // 'scope' of this type definition is also valid
                            // _outside_ the type definition, i.e. the return
                            // type does not capture the type variable being
                            // defined.  To this end, we expand the return type,
                            // and check whether the type variable being
                            // defined
                            // still occurs in it.

                            /// Expanded return type of the 'scope' expression.
                            let scopeType = expandType scopeEnv tscope.Type
                            /// Set of free type variables in the 'scope' type.
                            let scopeTypeFV = freeTypeVars scopeType
                            if (scopeTypeFV.Contains name) then
                                Error([(scope.Pos,
                                        $"type variable '%s{name} exits its scope")])
                            else
                               Ok {Pos = node.Pos; Env = env; Type = scopeType;
                                   Expr = Type(name, def, tscope)}
                        | Error(es) -> Error(es)
                    | Error(es) -> Error(es)

    | Ascription(ascr, expr) ->
        let tascr = resolvePretype env ascr
        let texpr = typer env expr
        match (tascr, texpr) with
        | Ok(tascr), Ok(texpr) when (isSubtypeOf env texpr.Type tascr) ->
            Ok { Pos = node.Pos; Env = env; Type = tascr; Expr = Ascription(ascr, texpr) }
        | Ok(tascr), Ok(texpr) ->
            Error([(node.Pos, $"expression type %O{texpr.Type} does not match "
                              + $"ascription type %O{tascr}")])
        | Ok _, Error(es) -> Error(es)
        | Error(es), tn ->
            let terrs = match tn with
                        | Ok _ -> es
                        | Error(es2) -> es @ es2
            Error(terrs)

    | Assertion(arg) ->
        match (typer env arg) with
        | Ok(targ) when (isSubtypeOf env targ.Type TBool) ->
            Ok { Pos = node.Pos; Env = env; Type = TUnit; Expr = Assertion(targ) }
        | Ok(targ) ->
            Error([(node.Pos, $"assertion: expected argument of type %O{TBool}, "
                              + $"found %O{targ.Type}")])
        | Error(es) -> Error(es)

    | Let(name, None, init, scope) ->
        letTyper node.Pos env name init scope false

    | Let(name, Some tpe, init, scope) ->
        letTypeAnnotTyper node.Pos env name tpe init scope false

    | LetMut(name, None, init, scope) ->
        letTyper node.Pos env name init scope true

    | LetMut(name, Some tpe, init, scope) ->
        letTypeAnnotTyper node.Pos env name tpe init scope true

    | LetRec(name, tpe, init, scope) ->
        letRecTyper node.Pos env name tpe init scope

    | Assign(target, expr) ->
        match ((typer env target), (typer env expr)) with
        | Ok(ttarget), Ok(texpr) when (isSubtypeOf env texpr.Type ttarget.Type) ->
            match ttarget.Expr with
            | Var(name) ->
                if (env.Mutables.Contains name) then
                    Ok { Pos = node.Pos; Env = env; Type = ttarget.Type;
                         Expr = Assign(ttarget, texpr) }
                else
                    Error([(node.Pos,
                            $"assignment to non-mutable variable %s{name}")])
            | FieldSelect(structTarget, field) ->
                match (expandType env structTarget.Type) with
                | TStruct(fields) ->
                    let fst3 (a, _, _) = a
                    // Find the field by name
                    let fieldInfo = List.tryFind (fun item -> (fst3 item) = field) fields
                    match fieldInfo with
                    | Some(_, _, isMutable) ->
                        // Check mutability here. If immutable we forbid assignment.
                        if not isMutable then
                            Error([(node.Pos, $"cannot assign to immutable field '%s{field}'")])
                        else
                            Ok { Pos = node.Pos; Env = env; Type = ttarget.Type;
                                Expr = Assign(ttarget, texpr) }
                    | None ->
                        Error([(node.Pos, $"struct has no field called '%s{field}'")])
                | _ -> failwith $"BUG: expected a struct type, got %O{structTarget.Type} in assignment of field"
            | ArrayElem _ ->
                Ok { Pos = node.Pos; Env = env; Type = ttarget.Type;
                     Expr = Assign(ttarget, texpr) }
            | _ -> Error([(node.Pos, "invalid assignment target")])
        | Ok(ttarget), Ok(texpr) ->
            Error([(texpr.Pos,
                    $"expected an expression of type %O{ttarget.Type}, "
                    + $" found %O{texpr.Type}")])
        | Error(es), Ok _ -> Error(es)
        | Ok _, Error(es) -> Error(es)
        | Error(es1), Error(es2) -> Error(es1 @ es2)

    | While(cond, body) ->
        match ((typer env cond), (typer env body)) with
        | Ok(tcond), Ok(tbody) when (isSubtypeOf env tcond.Type TBool) ->
            Ok { Pos = node.Pos; Env = env; Type = TUnit; Expr = While(tcond, tbody)}
        | Ok(tcond), Ok _ ->
            Error([(tcond.Pos, $"'while' condition: expected type %O{TBool}, "
                               + $"found %O{tcond.Type}")])
        | Ok(tcond), Error(es) ->
            Error((tcond.Pos, $"'while' condition: expected type %O{TBool}, "
                              + $"found %O{tcond.Type}") :: es)
        | Error(es), Ok _ -> Error(es)
        | Error(esCond), Error(esBody) -> Error(esCond @ esBody)

    | DoWhile(body, cond) ->
        match ((typer env body), (typer env cond)) with
        | Ok(tbody), Ok(tcond) when (isSubtypeOf env tcond.Type TBool) ->
            Ok { Pos = node.Pos; Env = env; Type = tbody.Type; Expr = DoWhile(tbody, tcond)}
        | Ok _, Ok(tcond) ->
            Error([(tcond.Pos, $"'DoWhile' condition: expected type %O{TBool}, "
                               + $"found %O{tcond.Type}")])
        | Error(es), Ok(tcond)  ->
            Error((tcond.Pos, $"'DoWhile' condition: expected type %O{TBool}, "
                              + $"found %O{tcond.Type}") :: es)
        | Ok _, Error(es) -> Error(es)
        | Error(esBody), Error(esCond) -> Error(esBody @ esCond)

    | Lambda(args, body) ->
        let argNames, argPretypes = List.unzip args
        /// Duplicate names in 'lambda' arguments
        let dups = Util.duplicates argNames
        if not dups.IsEmpty then
            Error([(node.Pos, $"duplicate argument names: %s{Util.formatSeq dups}")])
        else
            /// Tentatively-resolved types of all 'lambda' arguments
            let tryResArgTypes = List.map (fun t -> resolvePretype env t) argPretypes
            /// Errors (if any) which occurred during argument type resolution
            let argTypeErrors = collectErrors tryResArgTypes
            if not argTypeErrors.IsEmpty then Error(argTypeErrors)
            else
                /// List of resolved argument types
                let resArgTypes = List.map getOkValue tryResArgTypes
                /// Mapping from 'lambda' argument names to their resolved types
                let funArgsTypes = Map(List.zip argNames resArgTypes)
                /// Environment to type-check the function body, including the
                /// argument names and types
                let bodyEnv = {env with Vars = Util.addMaps env.Vars funArgsTypes}
                match (typer bodyEnv body) with
                | Ok(tbody) ->
                    Ok { Pos = node.Pos; Env = env;
                         Type = TFun(resArgTypes, tbody.Type);
                         Expr = Lambda(args, tbody) }
                | Error(es) -> Error(es)

    | Application(expr, args) ->
        match (typer env expr) with
        | Ok(texpr) ->
            match (expandType env texpr.Type) with
            | TFun(funArgTypes, funRetType) ->
                if funArgTypes.Length <> args.Length then
                    Error([(node.Pos, $"applying function to %d{args.Length} arguments, "
                                      + $"while it expects %d{funArgTypes.Length}")])
                else
                    /// Tentatively type-checked function call arguments
                    let argTypings = List.map (fun n -> typer env n) args
                    /// List of errors (if any) in argument typings
                    let errs = collectErrors argTypings
                    if not errs.IsEmpty then Error(errs)
                    else
                        /// List of well-typed function call arguments
                        let targs = List.map getOkValue argTypings
                        /// Does the given 'arg'ument have the given 't'ype?
                        let isArgBadlyTyped (arg: TypedAST, t: Type) =
                            not (isSubtypeOf arg.Env arg.Type t)
                        /// Application arguments whose types doesn't match the
                        /// corresponding type in 'funArgTypes'
                        let badArgs = List.filter isArgBadlyTyped
                                                   (List.zip targs funArgTypes)
                        if not badArgs.IsEmpty then
                            let errFormat (node: TypedAST, t: Type) =
                                (node.Pos, $"expected argument of type %O{t}, found %O{node.Type}")
                            let errors = List.map errFormat badArgs
                            Error(errors)
                        else
                            Ok { Pos = node.Pos; Env = env; Type = funRetType;
                                 Expr = Application(texpr, targs) }
            | t ->
                Error([(expr.Pos, $"cannot apply an expression of type %O{t} as a function")])
        | Error(es) -> Error(es)

    | StructCons(fields) ->
        let fieldNames, fieldNodes = List.unzip fields
        let dups = Util.duplicates fieldNames
        if not dups.IsEmpty then
            Error([(node.Pos, $"duplicate structure field names: %s{Util.formatSeq dups}")])
        else
            /// Typings (possibly with errors) of init expressions of all fields
            let initTypings = List.map (fun n -> typer env n) fieldNodes
            let errs = collectErrors initTypings
            if not errs.IsEmpty then Error(errs)
            else
                /// Typed AST nodes of init expressions, for all struct fields
                let typedInits = List.map getOkValue initTypings
                /// Types of each struct field (derived from their init expr)
                let fieldTypes = List.map (fun (t: TypedAST) -> t.Type) typedInits
                /// Pairs of field names and their respective type
                //let fieldNamesTypes = List.zip fieldNames fieldTypes
                let fieldNamesTypes = List.map2 (fun name typ -> (name, typ, true)) fieldNames fieldTypes
                /// Pairs of field names and typed AST node of init expression
                let fieldsTypedInits = List.zip fieldNames typedInits
                Ok { Pos = node.Pos; Env = env; Type = TStruct(fieldNamesTypes);
                     Expr = Expr.StructCons(fieldsTypedInits)}

    | FieldSelect(target, field) ->
        match (typer env target) with
        | Ok(texpr) ->
            match (expandType env texpr.Type) with
            | TStruct(fields) ->
                let fieldNames, fieldTypes, _ = List.unzip3 fields
                if not (List.contains field fieldNames) then
                    Error([(node.Pos, $"struct has no field called '%s{field}'")])
                else
                    let idx = List.findIndex (fun f -> f = field) fieldNames
                    Ok { Pos = node.Pos; Env = env; Type = fieldTypes[idx];
                         Expr = FieldSelect(texpr, field)}
            | _ -> Error([(node.Pos, $"cannot access struct field '%s{field}' "
                                     + $"on expression of type %O{texpr.Type}")])
        | Error(es) -> Error(es)

    | Pointer _ ->
        Error([(node.Pos, "pointers cannot be type-checked (by design!)")])

    | ArrayCons(length, init) ->
        let initTyping = typer env init
        let lengthTyping = typer env length
        match (lengthTyping, initTyping) with
        | Ok(tlength), Ok(tinit) when (isSubtypeOf env tlength.Type TInt) ->
            Ok { Pos = node.Pos; Env = env; Type = TArray(tinit.Type);
                 Expr = ArrayCons(tlength, tinit) }
        | Ok(tlength), Ok _ ->
            Error([(node.Pos, $"expected array length of type %O{TInt}, "
                              + $"found %O{tlength.Type}")])
        | Error(es), Ok _
        | Ok _, Error(es) -> Error(es)
        | Error(es1), Error(es2) -> Error(es1 @ es2)

    | ArrayElem(target, index) ->
        match (typer env target) with
        | Ok(ttarget) ->
            match (expandType env ttarget.Type) with
            | TArray elemType ->
                match (typer env index) with
                | Ok(tindex) when (isSubtypeOf env tindex.Type TInt) ->
                    Ok { Pos = node.Pos; Env = env; Type = elemType;
                         Expr = ArrayElem(ttarget, tindex) }
                | Ok(tindex) -> Error([(node.Pos, $"expected array index of type %O{TInt}, "
                                        + $"found %O{tindex.Type}")])
                | Error(es) -> Error(es)
            | _ -> Error([(node.Pos, $"cannot access array element on expression of type %O{ttarget.Type}")])
        | Error(es) -> Error(es)

    | ArrayLength(target) ->
        match (typer env target) with
        | Ok(ttarget) ->
            match (expandType env ttarget.Type) with
            | TArray _ ->
                Ok { Pos = node.Pos; Env = env; Type = TInt;
                     Expr = ArrayLength(ttarget) }
            | _ -> Error([(node.Pos, $"cannot access array length on expression of type %O{ttarget.Type}")])
        | Error(es) -> Error(es)

    //Copy of structures
    //Arg needs to be of struct type
    | Copy(arg) ->
        match (typer env arg) with
        | Ok(targ) ->
            match (expandType env targ.Type) with
            | TStruct _ ->
                Ok{ Pos = node.Pos; Env = env; Type = targ.Type; Expr = Copy(targ) }
            | _ -> Error([(node.Pos, $"Cannot copy expression of type %O{targ.Type}. Only struct types can be copied")])
        | Error(es) -> Error(es)


    | UnionCons(label, expr) ->
        match (typer env expr) with
        | Ok(texpr) ->
            // We type the union instance with the most precise labelled union
            // type that contains it
            Ok { Pos = node.Pos; Env = env; Type = TUnion([label, texpr.Type]);
                 Expr = UnionCons(label, texpr) }
        | Error(es) -> Error(es)

    | Match(expr, matchCases) ->
        /// Duplicate labels in the pattern matching cases
        let dups = Util.duplicates ((List.map (fun (label,_,_) -> label)) matchCases)
        if not dups.IsEmpty then
            Error([(expr.Pos, $"duplicate case labels in pattern matching: %s{Util.formatSeq dups}")])
        else
            match (typer env expr) with
            | Ok(texpr) ->
                match (expandType env texpr.Type) with
                | TUnion(unionCases) ->
                    let unionLabels, unionTypes = List.unzip unionCases
                    let matchLabels, _, _ = List.unzip3 matchCases

                    /// Mapper function to verify that all labels in the matched expression union type are covered
                    let verifyUnionCase (label: string): Result<string, TypeErrors> =
                        if List.contains label matchLabels
                        then Ok(label)
                        else Error([(expr.Pos, $"union case not covered in pattern-matching: %s{label}")])
                    let coveredCases = List.map verifyUnionCase unionLabels

                    /// The function 'caseTyper' is mapped over all
                    /// 'matchCases': it looks for the matched label in
                    /// 'unionLabels', extracts the corresponding type from
                    /// 'unionTypes', and type-checks the match continuation by
                    /// introducing the matched variable and type in the
                    /// environment.
                    let caseTyper (label: string, v: string, cont: UntypedAST): TypingResult =
                        match (List.tryFindIndex (fun l -> l = label) unionLabels) with
                        | Some(i) ->
                            /// Updated environment for type-checking the union
                            /// case continuation
                            let env2 = {env with Vars = env.Vars.Add(v, unionTypes[i])}
                            typer env2 cont
                        | None -> Error([(cont.Pos, $"invalid match case: %s{label} for type %O{texpr.Type}")])
                    /// Typed continuations (possibly with errors)
                    let rawTypedConts = List.map caseTyper matchCases

                    /// Typing errors in continuations
                    let errors = (collectErrors rawTypedConts) @ (collectErrors coveredCases)
                    if errors.IsEmpty then
                        /// Typed continuations, without errors
                        let typedConts = List.map getOkValue rawTypedConts

                        try
                            /// Desired type for all union cases - LUB of all continuation types
                            let matchType = typedConts
                                            |> List.map _.Type
                                            |> List.reduce (fun acc t ->
                                                match leastUpperBound env node.Pos acc t with
                                                | Ok(lubType) -> lubType
                                                | Error es -> raise (LUBTypeError es))
                            /// Has the given AST node a "bad" type that is not a subtype of 'matchType'?
                            let hasBadType (c: TypedAST) =
                                not (isSubtypeOf env c.Type matchType)
                            /// List of match continuation types that are not compatible with 'matchType'
                            let badTypes = List.filter hasBadType typedConts[1..]
                            if badTypes.IsEmpty then
                                /// Match case labels and variables
                                let caseLabels, caseVars, _ = List.unzip3 matchCases
                                /// Typed match cases
                                let tcases = List.zip3 caseLabels caseVars typedConts
                                Ok { Pos = node.Pos; Env = env; Type = matchType;
                                     Expr = Match(texpr, tcases)}
                            else
                                let errFmt (c: TypedAST) =
                                    (c.Pos, $"pattern match result type mismatch: "
                                            + $"expected %O{matchType}, found %O{c.Type}")
                                Error(List.map errFmt badTypes)
                        with | LUBTypeError(es) -> // If LUB computation fails, report an error
                            Error([(node.Pos, $"Cannot find a common LUB type for match cases")] @ es)
                    else Error(errors)
                | _ ->
                    Error([(expr.Pos, $"cannot match on expression of type %O{texpr.Type}")])
            | Error(es) -> Error(es)

    | ArraySlice(target, startIdx, endIdx) ->
        match (typer env target) with
        | Ok(ttarget) ->
            match (expandType env ttarget.Type) with
            | TArray elemType ->
                match (typer env startIdx, typer env endIdx) with
                | Ok(tstart), Ok(tend) when (isSubtypeOf env tstart.Type TInt) &&
                                            (isSubtypeOf env tend.Type TInt) ->
                    Ok { Pos = node.Pos; Env = env; Type = TArray elemType;
                         Expr = ArraySlice(ttarget, tstart, tend) }
                | Ok(tstart), Ok(tend) -> Error([(node.Pos, $"expected array slice indices of type %O{TInt}, "
                                                          + $"found %O{tstart.Type} and %O{tend.Type}")])
                | es1, es2 -> mergeErrors (es1, es2)
            | _ -> Error([(node.Pos, $"cannot create array slice on expression of type %O{ttarget.Type}")])
        | Error(es) -> Error(es)

/// Compute the typing of a binary numerical operation, by computing and
/// combining the typings of the 'lhs' and 'rhs'.  The argument 'descr' (used in
/// error messages) specifies which expression is being typed, while 'pos'
/// specifies its position.  In case the 'lhs' and 'rhs' have the same
/// (numerical) type, return a tuple containing the type of the resulting
/// numerical expression, and the typed ASTs of the 'lhs' and 'rhs'.  Otherwise,
/// return type errors.
and internal binaryNumericalOpTyper descr pos (env: TypingEnv)
                                    (lhs: UntypedAST)
                                    (rhs: UntypedAST): Result<Type * TypedAST * TypedAST, TypeErrors> =
    let tlhs = typer env lhs
    let trhs = typer env rhs
    match (tlhs, trhs) with
    | Ok(ln), Ok(rn) when (isSubtypeOf env ln.Type TInt)
                            && (isSubtypeOf env rn.Type TInt) ->
        Ok(TInt, ln, rn)
    | Ok(ln), Ok(rn) when (isSubtypeOf env ln.Type TFloat)
                            && (isSubtypeOf env rn.Type TFloat) ->
        Ok(TFloat, ln, rn)
    | Ok(ln), Ok(rn) when (isSubtypeOf env ln.Type TFloat)
                          && (isSubtypeOf env rn.Type TInt)
                          && (match rn.Expr with | IntVal _ -> true | _ -> false) ->
        let n = match rn.Expr with
                | IntVal x -> x
                | _ -> 0
        Ok(TFloat, ln, {Pos = rn.Pos; Env = env; Type = TFloat; Expr = FloatVal(single n)})

    | Ok(t1), Ok(t2) ->
        Error([(pos, $"%s{descr}: expected arguments of type "
                     + $"between %O{TInt} or %O{TFloat} (only right hand type promotion), "
                     + $"found %O{t1.Type} and %O{t2.Type}")])
    | otherwise -> mergeErrors otherwise

/// Perform the typing of a binary logical operation, by computing the typings
/// of the 'lhs' and 'rhs'.  The argument 'descr' (used in error messages)
/// specifies which expression is being typed, while 'pos' specifies its
/// position.  In case the 'lhs' and 'rhs' have type Bool, return a tuple
/// containing the typed ASTs of the 'lhs' and 'rhs'. Otherwise, return type
/// errors.
and internal binaryBooleanOpTyper descr pos (env: TypingEnv)
                                  (lhs: UntypedAST)
                                  (rhs: UntypedAST): Result<TypedAST * TypedAST, TypeErrors> =
    let tlhs = typer env lhs
    let trhs = typer env rhs
    match (tlhs, trhs) with
    | Ok(ln), Ok(rn) when (isSubtypeOf env ln.Type TBool)
                            && (isSubtypeOf env rn.Type TBool) ->
        Ok(ln, rn)
    | Ok(t1), Ok(t2) ->
        Error([(pos, $"logical '%s{descr}': expected arguments of type %O{TBool}, "
                     + $"found %O{t1.Type} and %O{t2.Type}")])
    | otherwise -> mergeErrors otherwise

/// Perform the typing of a relation between numerical values, by computing the
/// typings of the 'lhs' and 'rhs'.  The argument 'descr' (used in error
/// messages) specifies which expression is being typed, while 'pos' specifies
/// its position.  In case the 'lhs' and 'rhs' have the same (numerical) type,
/// return a tuple containing the typed ASTs of the 'lhs' and 'rhs'. Otherwise,
/// return type errors.
and internal numericalRelationTyper descr pos (env: TypingEnv)
                                    (lhs: UntypedAST)
                                    (rhs: UntypedAST): Result<TypedAST * TypedAST, TypeErrors> =
    let tlhs = typer env lhs
    let trhs = typer env rhs
    match (tlhs, trhs) with
    | Ok(ln), Ok(rn) when (isSubtypeOf env ln.Type TInt)
                            && (isSubtypeOf env rn.Type TInt) ->
        Ok(ln, rn)
    | Ok(ln), Ok(rn) when (isSubtypeOf env ln.Type TFloat)
                            && (isSubtypeOf env rn.Type TFloat) ->
        Ok(ln, rn)
    | Ok(t1), Ok(t2) ->
        Error([(pos, $"relation '%s{descr}': expected arguments of a same type "
                     + $"between %O{TInt} or %O{TFloat}, "
                     + $"found %O{t1.Type} and %O{t2.Type}")])
    | otherwise -> mergeErrors otherwise

/// Perform the typing of the argument of a 'print' or 'println' expression at
/// the given 'pos'ition, using the given 'env'ironment.  The argument 'descr'
/// (used in error messages) specifies which expression is being typed, while
/// 'pos' specifies its position.  Return a typed argument in case of success.
/// Otherwise, return type errors.
and internal printArgTyper descr pos (env: TypingEnv) (arg: UntypedAST): Result<TypedAST, TypeErrors> =
    /// Types of values that can be printed.
    let printables = [TBool; TInt; TFloat; TString]

    let printableExpanded = List.map string printables @
                                            ["TStruct"; "TArray"; "TFun"; "TUnion"]
    let isPrintableType t =
        if List.exists (isSubtypeOf env t) printables then true
        else match t with
             | TStruct _ -> true
             | TArray _ -> true
             | TFun _ -> true
             | TUnion _ -> true
             | _ -> false

    match (typer env arg) with
    | Ok(targ) when List.exists (isSubtypeOf env targ.Type) printables ->
        Ok(targ)
    | Ok(targ) when (isPrintableType (expandType targ.Env targ.Type))->
        Ok(targ)
    | Ok(targ) ->
        Error([(pos, $"%s{descr}: expected argument of a type among "
                        + $"%s{Util.formatAsSet printableExpanded}, found %O{targ.Type}")])
    | Error(es) -> Error(es)

/// Perform the typing of a 'let...' binding (without type annotations).  The
/// arguments are: the 'pos'ition of the "let..." expression, the typing
/// 'env'ironment, the 'name' of the declared variable, the 'init'ialisation AST
/// node, and the 'scope' expression of the 'let...' binder.
and internal letTyper pos (env: TypingEnv) (name: string) (init: UntypedAST)
                      (scope: UntypedAST) (isMutable: bool): TypingResult =
    match (typer env init) with
    | Ok(tinit) ->
        /// Variables and types to type-check the 'let...' scope: we add the
        /// newly-declared variable and its type (obtained from the 'init'
        /// sub-expression) to the typing environment
        let envVars2 = env.Vars.Add(name, tinit.Type)
        /// Mutable variables in the 'let...' scope: if we are declaring an
        /// immutable variable, we remove it from the known mutables
        /// variables (if present); otherwise, if we are declaring a mutable
        /// variable, we add it to the known mutable variables.
        let envMutVars2 = if isMutable then env.Mutables.Add(name)
                                       else env.Mutables.Remove(name)
        /// Environment for type-checking the 'let...' scope
        let env2 = {env with Vars = envVars2
                             Mutables = envMutVars2}
        match (typer env2 scope) with // Recursively type the scope
        | Ok(tscope) ->
            /// Typed "let" expression to be returned
            let tLetExpr = if isMutable then LetMut(name, None, tinit, tscope)
                                        else Let(name, None, tinit, tscope)
            Ok { Pos = pos; Env = env; Type = tscope.Type;
                 Expr = tLetExpr }
        | Error(es) -> Error(es)
    | Error(es) -> Error(es)

/// Perform the typing of a 'let...' binding with a type annotation.  The
/// arguments are: the 'pos'ition of the "let..." expression, the typing
/// 'env'ironment, the 'name' of the declared variable, its pretype annotation
/// ('tannot'), the 'init'ialisation AST node, and the 'scope' of the 'let...'
/// binder.
and internal letTypeAnnotTyper pos (env: TypingEnv) (name: string)
                               (tannot: PretypeNode) (init: UntypedAST)
                               (scope: UntypedAST) (isMutable: bool): TypingResult =
    match (resolvePretype env tannot) with
    | Ok(letVariableType) ->
        match (typer env init) with
        | Ok(tinit) ->
            if not (isSubtypeOf env tinit.Type letVariableType)
                then Error [(pos, $"variable '%s{name}' of type %O{letVariableType} "
                                  + $"initialized with expression of incompatible type %O{tinit.Type}")]
                else
                    /// Variables and types to type-check the 'let...' scope: we
                    /// add the newly-declared variable and its type (obtained
                    /// from the resolved type annotation) to the typing
                    /// environment
                    let envVars2 = env.Vars.Add(name, letVariableType)
                    /// Mutable variables in the 'let...' scope: if we are declaring a mutable
                    /// variable, we add it to the known mutables variables. Otherwise for an
                    /// immutable variable, we remove it from the known mutables variables (if present).
                    let envMutVars2 = if isMutable then env.Mutables.Add(name)
                                                   else env.Mutables.Remove(name)
                    /// Environment for type-checking the 'let...' scope
                    let env2 = { env with Vars = envVars2
                                          Mutables = envMutVars2 }
                    match (typer env2 scope) with // Recursively type the scope
                    | Ok(tscope) ->
                        /// Typed "let" expression to be returned
                        let tLetExpr = if isMutable then LetMut(name, Some tannot, tinit, tscope)
                                        else Let(name, Some tannot, tinit, tscope)
                        Ok { Pos = pos; Env = env; Type = tscope.Type;
                             Expr = tLetExpr }
                    | Error(es) -> Error(es)
        | Error(es) -> Error(es)
    | Error(es) -> Error(es)
and internal letRecTyper pos (env: TypingEnv)
    (name: string) (tannot: PretypeNode)
    (init: UntypedAST) (scope: UntypedAST): TypingResult =
    match init.Expr with
    | Lambda _ ->
        match (resolvePretype env tannot) with
        | Ok(letFunType) ->
            let env' = { env with Vars = env.Vars.Add(name, letFunType)
                                  Mutables = env.Mutables.Remove(name) }
            match (typer env' init) with
            | Ok(initType) ->
                if not (isSubtypeOf env' initType.Type letFunType)
                    then Error [(pos, $"function '%s{name}' of type %O{letFunType} "
                                    + $"initialized with expression of incompatible type %O{initType.Type}")]
                    else
                        match (typer env' scope) with
                        | Ok(scopeType) ->
                            Ok { Pos = pos; Env = env; Type = scopeType.Type;
                                 Expr = LetRec(name, tannot, initType, scopeType) }
                        | Error(es) -> Error(es)
            | Error(es) -> Error(es)
        | Error(es) -> Error(es)
    | _ -> Error([(pos, $"function '%s{name}' initialized with non-lambda expression")])

/// Perform type checking of the given untyped AST.  Return a well-typed AST in
/// case of success, or a sequence of error messages in case of failure.
let typecheck (node: UntypedAST): TypingResult =
    typer { Vars = Map[]; TypeVars = Map[]; Mutables = Set[] } node
