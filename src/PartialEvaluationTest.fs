// hyggec - The didactic compiler for the Hygge programming language.
// Copyright (C) 2026 Technical University of Denmark
// Author: Adrian Zvizdenco <s204683@dtu.dk>
// Released under the MIT license (see LICENSE.md for details)

/// Test helpers for partial evaluation.
module PartialEvaluationTest

open Expecto
open TestUtils


let internal testPartialEvalCodegen (file: string) (expected: int) =
    match (Util.parseFile file) with
    | Error(e) -> failwith $"Parsing failed: %s{e}"
    | Ok(ast) ->
        match (Typechecker.typecheck ast) with
        | Error(es) -> failwith $"Typing failed: %s{formatErrors es}"
        | Ok(tast) ->
            let opt = PartialEvaluation.optimize tast
            let anf = ANF.transform opt
            let asm = ANFRISCVCodegen.codegen anf 3u
            let explainExpected = RARS.explainExitCode expected
            let exit = RARS.launchOptWithInput (asm.ToString()) false true (stdinForTestFile file)
            let explainExit = RARS.explainExitCode exit
            Expect.equal exit expected ($"RARS should have exited with code %d{expected} (%s{explainExpected}), "
                                        + $"got %d{exit} (%s{explainExit})")


let internal testPartialEvalFoldsPrintedInt (file: string) (expected: int) =
    match (Util.parseFile file) with
    | Error(e) -> failwith $"Parsing failed: %s{e}"
    | Ok(ast) ->
        match (Typechecker.typecheck ast) with
        | Error(es) -> failwith $"Typing failed: %s{formatErrors es}"
        | Ok(tast) ->
            let optimized = PartialEvaluation.optimize tast
            Expect.isFalse (PartialEvaluation.containsPointer optimized)
                           "Optimized AST must not contain interpreter pointers"
            match optimized.Expr with
            | AST.PrintLn arg ->
                match arg.Expr with
                | AST.IntVal actual ->
                    Expect.equal actual expected "Read-only pointer expression should fold to the expected integer"
                | _ ->
                    failwith $"Expected a folded integer print argument, got %s{PrettyPrinter.prettyPrint arg}"
            | _ ->
                failwith $"Expected the output expression to be preserved, got %s{PrettyPrinter.prettyPrint optimized}"


let internal testPartialEvalPreservesUnknownConditionalMutableStruct (file: string) =
    match (Util.parseFile file) with
    | Error(e) -> failwith $"Parsing failed: %s{e}"
    | Ok(ast) ->
        match (Typechecker.typecheck ast) with
        | Error(es) -> failwith $"Typing failed: %s{formatErrors es}"
        | Ok(tast) ->
            let optimized = PartialEvaluation.optimize tast
            Expect.isFalse (PartialEvaluation.containsPointer optimized)
                           "Optimized AST must not contain interpreter pointers"
            match optimized.Expr with
            | AST.LetMut(_, _, _, { Expr = AST.Seq [_; assertion] }) ->
                match assertion.Expr with
                | AST.If({ Expr = AST.Eq(lhs, rhs) }, _, _)
                | AST.Assertion({ Expr = AST.Eq(lhs, rhs) }) ->
                    match lhs.Expr, rhs.Expr with
                    | AST.FieldSelect({ Expr = AST.Var _ }, _), AST.IntVal 1 -> ()
                    | _ ->
                        failwith "Expected the assertion to depend on the mutable struct field"
                | _ ->
                    failwith "Expected the assertion to remain conditional after the mutable write"
            | _ ->
                failwith $"Expected a mutable struct and conditional assertion, got %s{PrettyPrinter.prettyPrint optimized}"


let internal testPartialEvalPreservesUnknownMatchMutableStruct (file: string) =
    match (Util.parseFile file) with
    | Error(e) -> failwith $"Parsing failed: %s{e}"
    | Ok(ast) ->
        match (Typechecker.typecheck ast) with
        | Error(es) -> failwith $"Typing failed: %s{formatErrors es}"
        | Ok(tast) ->
            let optimized = PartialEvaluation.optimize tast
            Expect.isFalse (PartialEvaluation.containsPointer optimized)
                           "Optimized AST must not contain interpreter pointers"
            match optimized.Expr with
            | AST.LetMut(_, _, _, { Expr = AST.Let(_, _, _, { Expr = AST.Seq [matchExpr; assertion] }) }) ->
                match matchExpr.Expr with
                | AST.Match(_, [(_, _, leftCase); (_, _, rightCase)]) ->
                    let isFieldWrite (value: int) (caseBody: AST.Node<_, _>) =
                        match caseBody.Expr with
                        | AST.Assign({ Expr = AST.FieldSelect({ Expr = AST.Var _ }, _) },
                                     { Expr = AST.IntVal actual }) -> actual = value
                        | _ -> false
                    Expect.isTrue (isFieldWrite 1 leftCase && isFieldWrite 2 rightCase)
                                   "Expected both match alternatives to retain their struct writes"
                    match assertion.Expr with
                    | AST.If({ Expr = AST.Eq(lhs, rhs) }, _, _)
                    | AST.Assertion({ Expr = AST.Eq(lhs, rhs) }) ->
                        match lhs.Expr, rhs.Expr with
                        | AST.FieldSelect({ Expr = AST.Var _ }, _), AST.IntVal 1 -> ()
                        | _ ->
                            failwith "Expected the assertion to depend on the mutable struct field"
                    | _ ->
                        failwith "Expected the assertion to remain conditional after the match"
                | _ ->
                    failwith "Expected the unknown match alternatives to remain residual"
            | _ ->
                failwith $"Expected a mutable struct, unknown match, and conditional assertion, got %s{PrettyPrinter.prettyPrint optimized}"


let internal testPartialEvalRetainsLoop (file: string) =
    match (Util.parseFile file) with
    | Error(e) -> failwith $"Parsing failed: %s{e}"
    | Ok(ast) ->
        match (Typechecker.typecheck ast) with
        | Error(es) -> failwith $"Typing failed: %s{formatErrors es}"
        | Ok(tast) ->
            let optimized = PartialEvaluation.optimize tast
            Expect.isTrue (PartialEvaluation.containsLoop optimized)
                           "A loop that exceeds optimization fuel should remain residual"


let internal testPartialEvalPreservesCapturedMutable (file: string) =
    match (Util.parseFile file) with
    | Error(e) -> failwith $"Parsing failed: %s{e}"
    | Ok(ast) ->
        match (Typechecker.typecheck ast) with
        | Error(es) -> failwith $"Typing failed: %s{formatErrors es}"
        | Ok(tast) ->
            let optimized = PartialEvaluation.optimize tast
            Expect.isTrue (PartialEvaluation.containsCapturedMutable optimized)
                           "Captured mutable binding should remain in the optimized AST"
            Expect.isFalse (PartialEvaluation.containsPointer optimized)
                            "Optimized AST must not contain interpreter pointers"
            Expect.equal (PrettyPrinter.prettyPrint optimized) (PrettyPrinter.prettyPrint tast)
                        "Captured mutable program should be preserved without promotion"

            // Typed-AST codegen supports captured mutable closures; ANF codegen lacks closure conversion.
            let asm = RISCVCodegen.codegen optimized
            let exit = RARS.launchOptWithInput (asm.ToString()) false true (stdinForTestFile file)
            Expect.equal exit 0 "Preserved captured mutable program should compile and run"


let internal testPartialEvalRetainsLoopAndRuns (file: string) =
    match (Util.parseFile file) with
    | Error(e) -> failwith $"Parsing failed: %s{e}"
    | Ok(ast) ->
        match (Typechecker.typecheck ast) with
        | Error(es) -> failwith $"Typing failed: %s{formatErrors es}"
        | Ok(tast) ->
            let optimized = PartialEvaluation.optimize tast
            Expect.isTrue (PartialEvaluation.containsLoop optimized)
                           "A loop with unmodeled effects should remain residual"
            let anf = ANF.transform optimized
            let asm = ANFRISCVCodegen.codegen anf 3u
            let exit = RARS.launchOptWithInput (asm.ToString()) false true (stdinForTestFile file)
            Expect.equal exit 0 "Residual loop should preserve runtime behavior"


let internal testPartialEvalUnrollsLoop (file: string) =
    match (Util.parseFile file) with
    | Error(e) -> failwith $"Parsing failed: %s{e}"
    | Ok(ast) ->
        match (Typechecker.typecheck ast) with
        | Error(es) -> failwith $"Typing failed: %s{formatErrors es}"
        | Ok(tast) ->
            let optimized = PartialEvaluation.optimize tast
            Expect.isFalse (PartialEvaluation.containsLoop optimized)
                            "A statically bounded loop should be fully unrolled"
