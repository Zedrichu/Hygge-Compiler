// hyggec - The didactic compiler for the Hygge programming language.
// Copyright (C) 2023 Technical University of Denmark
// Author: Alceste Scalas <alcsc@dtu.dk>
// Released under the MIT license (see LICENSE.md for details)

/// Compiler test suite.
module Test

open Expecto

open RISCV
// See https://github.com/haf/expecto


/// Collect and sort the test files in a test directory (which is obtained by
/// combining the given paths).
let internal getFilesInTestDir paths =
    // FIXME: workaround to fix the current directory when running 'dotnet test'
    // See: https://github.com/microsoft/vstest/issues/2004
    let dllPath = System.Reflection.Assembly.GetExecutingAssembly().Location
    let newPath = System.IO.Path.Combine(dllPath, "../../../..")
    System.IO.Directory.SetCurrentDirectory(newPath)

    let curDir = System.IO.Directory.GetCurrentDirectory()
    let dir = List.toArray(curDir :: "tests" :: paths) |> System.IO.Path.Combine
    System.IO.Directory.EnumerateFiles(dir, "*.hyg",
                                       System.IO.SearchOption.AllDirectories) |> Seq.toList |> List.sort

/// Create an easy-to-read test case name from the given file, which should
/// represent a test case under the given paths.
let internal testCaseName paths file =
    let curDir = System.IO.Directory.GetCurrentDirectory()
    let dir = List.toArray(curDir :: "tests" :: paths) |> System.IO.Path.Combine
    let relFile = System.IO.Path.GetRelativePath(dir, file)
    relFile.Remove(relFile.Length - 4) // Remove the ".hyg" extension


/// Format a bunch of type errors into a single string.
let internal formatErrors (es: Typechecker.TypeErrors): string =
    List.fold (fun acc e -> acc + (Util.formatMsg e) + Util.nl) "" es


/// Read optional stdin data stored beside a source test as '<source file>.stdin'.
let internal stdinForTestFile (file: string): string option =
    let stdinFile = file + ".stdin"
    if System.IO.File.Exists(stdinFile) then
        Some (System.IO.File.ReadAllText(stdinFile))
    else
        None


/// Compile a source file and run the resulting assembly code on RARS, checking
/// whether its return code matches the expected one.
let internal testCodegen (file: string) (expected: int) =
    match (Util.parseFile file) with
    | Error(e) -> failwith $"Parsing failed: %s{e}"
    | Ok(ast) ->
        match (Typechecker.typecheck ast) with
        | Error(es) -> failwith $"Typing failed: %s{formatErrors es}"
        | Ok(tast) ->
            let asm = RISCVCodegen.codegen tast
            let explainExpected = RARS.explainExitCode expected
            let exit = RARS.launchOptWithInput (asm.ToString()) false true (stdinForTestFile file)
            let explainExit = RARS.explainExitCode exit
            Expect.equal exit expected ($"RARS should have exited with code %d{expected} (%s{explainExpected}), "
                                        + $"got %d{exit} (%s{explainExit})")


/// Compile a source file with peephole optimization and run the resulting
/// Assembly code on RARS, checking whether its return code matches the expected
/// one. Peephole optimization may be more meaningful after ANF transformation.
let internal testPeepholeOptimisedCodegen (file: string) (expected: int) =
    match (Util.parseFile file) with
    | Error(e) -> failwith $"Parsing failed: %s{e}"
    | Ok(ast) ->
        match (Typechecker.typecheck ast) with
        | Error(es) -> failwith $"Typing failed: %s{formatErrors es}"
        | Ok(typedAst) ->
            let logMetrics (cls: string) (asm: Asm) (opt: Asm) =
                let beforeCount = asm.GetText |> List.length
                let afterCount = opt.GetText |> List.length
                let reduction = beforeCount - afterCount
                Log.info $"Peephole {cls}: {beforeCount} → {afterCount} instructions (reduced by {reduction})"

            // Apply Peephole optimization on normal AST codegen
            let asm = RISCVCodegen.codegen typedAst
            let optAsm = Peephole.optimize asm

            logMetrics "Typed AST Codegen" asm optAsm
            let explainExpected = RARS.explainExitCode expected
            let exit = RARS.launchOptWithInput (optAsm.ToString()) false true (stdinForTestFile file)
            let explainExit = RARS.explainExitCode exit
            Expect.equal exit expected ($"RARS should have exited with code %d{expected} (%s{explainExpected}), "
                                        + $"got %d{exit} (%s{explainExit})")

            // Apply Peephole optimization after ANF transform & codegen
            let anf = ANF.transform typedAst
            let anfAsm = ANFRISCVCodegen.codegen anf 3u
            let optAnfAsm = Peephole.optimize anfAsm

            logMetrics "ANF Transform & Codegen" anfAsm optAnfAsm
            let explainExpected = RARS.explainExitCode expected
            let exit = RARS.launchOptWithInput (optAnfAsm.ToString()) false true (stdinForTestFile file)
            let explainExit = RARS.explainExitCode exit
            Expect.equal exit expected ($"RARS should have exited with code %d{expected} (%s{explainExpected}), "
                                        + $"got %d{exit} (%s{explainExit})")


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


/// Compile a source file after transforming it into ANF, and run the resulting
/// assembly code on RARS, checking whether its return code matches the expected
/// one. For this test, the ANF-based compilation uses just 3 registers.
let internal testANFCodegen (file: string) (expected: int) =
    match (Util.parseFile file) with
    | Error(e) -> failwith $"Parsing failed: %s{e}"
    | Ok(ast) ->
        match (Typechecker.typecheck ast) with
        | Error(es) -> failwith $"Typing failed: %s{formatErrors es}"
        | Ok(tast) ->
            let anf = ANF.transform tast
            let asm = ANFRISCVCodegen.codegen anf 3u
            let explainExpected = RARS.explainExitCode expected
            let exit = RARS.launch (asm.ToString()) false (stdinForTestFile file)
            let explainExit = RARS.explainExitCode exit
            Expect.equal exit expected ($"RARS should have exited with code %d{expected} (%s{explainExpected}), "
                                        + $"got %d{exit} (%s{explainExit})")


/// Return an Expecto test list for the given phase of the compiler. Note that
/// the phase name must match the name of a subdirectory of 'tests/' containing
/// 'pass/' and 'fail/' subdirectories. The given 'passTestFun' and
/// 'failTestFun' are applied to each file with extension '.hyg' found under
/// the 'pass/' and 'fail/' directories, respectively.
let internal createTestList (phase: string) (passTestFun: string -> unit)
                                            (failTestFun: string -> unit)=
    testList phase [
        testList "pass" (
            getFilesInTestDir [phase; "pass"] |> List.map ( fun file ->
                testCase (testCaseName [phase; "pass"] file) <| fun _ ->
                    passTestFun file
            )
        )
        testList "fail" (
            getFilesInTestDir [phase; "fail"] |> List.map ( fun file ->
                testCase (testCaseName [phase; "fail"] file) <| fun _ ->
                    failTestFun file
            )
        )
    ]


[<Tests>]
let tests = testList "tests" [
    createTestList "lexer"
        <| fun file ->
            Expect.isOk (Util.lexFile file) "Lexing failed"
        <| fun file ->
            Expect.isError (Util.lexFile file) "Lexing should have failed"
    createTestList "parser"
        <| fun file ->
            Expect.isOk (Util.parseFile file) "Parsing failed"
        <| fun file ->
            Expect.isError (Util.parseFile file) "Parsing should have failed"
    createTestList "typechecker"
        <| fun file ->
            match (Util.parseFile file) with
            | Error(e) -> failwith $"Parsing failed: %s{e}"
            | Ok(ast) -> Expect.isOk (Typechecker.typecheck ast) "Typing failed"
        <| fun file ->
            match (Util.parseFile file) with
            | Error(e) -> failwith $"Parsing failed: %s{e}"
            | Ok(ast) -> Expect.isError (Typechecker.typecheck ast) "Typing should have failed"
    createTestList "interpreter"
        <| fun file ->
            match (Util.parseFile file) with
            | Error(e) -> failwith $"Parsing failed: %s{e}"
            | Ok(ast) ->
                let last = Interpreter.reduceFully ast (Some (fun _ -> "")) (Some ignore)
                Expect.isFalse (Interpreter.isStuck last) "Interpreter reached a stuck expression"
        <| fun file ->
            match (Util.parseFile file) with
            | Error(e) -> failwith $"Parsing failed: %s{e}"
            | Ok(ast) ->
                let last = Interpreter.reduceFully ast (Some (fun _ -> "")) (Some ignore)
                Expect.isTrue (Interpreter.isStuck last)
                              "Interpreter should have reached a stuck expression"
    createTestList "interpreter-anf"
        <| fun file ->
            match (Util.parseFile file) with
            | Error(e) -> failwith $"Parsing failed: %s{e}"
            | Ok(ast) ->
                let anf = ANF.transform ast
                let last = Interpreter.reduceFully anf (Some (fun _ -> "")) (Some ignore)
                Expect.isFalse (Interpreter.isStuck last) "Interpreter reached a stuck expression"
        <| fun file ->
            match (Util.parseFile file) with
            | Error(e) -> failwith $"Parsing failed: %s{e}"
            | Ok(ast) ->
                let anf = ANF.transform ast
                let last = Interpreter.reduceFully anf (Some (fun _ -> "")) (Some ignore)
                Expect.isTrue (Interpreter.isStuck last)
                              "Interpreter should have reached a stuck expression"
    createTestList "codegen"
        <| fun file ->
            testCodegen file 0
        <| fun file ->
            testCodegen file RISCVCodegen.assertExitCode
    createTestList "codegen-anf"
        <| fun file ->
            testANFCodegen file 0
        <| fun file ->
            testANFCodegen file RISCVCodegen.assertExitCode
    createTestList "opt-peephole"
        <| fun file ->
            testPeepholeOptimisedCodegen file 0
        <| fun file ->
            testPeepholeOptimisedCodegen file RISCVCodegen.assertExitCode
    createTestList "opt-partial-eval"
        <| fun file ->
            testPartialEvalCodegen file 0
        <| fun file ->
            testPartialEvalCodegen file RISCVCodegen.assertExitCode
    testList "opt-partial-eval-residual" [
        testCase "true loop fuel exhaustion" <| fun _ ->
            testPartialEvalRetainsLoop "tests/opt-partial-eval/residual/true-loop-fuel-exhaustion.hyg"
        testCase "print in loop body" <| fun _ ->
            testPartialEvalRetainsLoopAndRuns "tests/opt-partial-eval/residual/032-print-in-loop-body.hyg"
        testCase "allocation in loop body" <| fun _ ->
            testPartialEvalRetainsLoopAndRuns "tests/opt-partial-eval/residual/033-allocation-in-loop-body.hyg"
        testCase "effectful loop condition" <| fun _ ->
            testPartialEvalRetainsLoopAndRuns "tests/opt-partial-eval/residual/035-effectful-loop-condition.hyg"
    ]
    testList "opt-partial-eval-static-loops" [
        testCase "tracked local while update" <| fun _ ->
            testPartialEvalUnrollsLoop "tests/opt-partial-eval/pass/026-tracked-local-while-update.hyg"
        testCase "loop-local mutable assignment" <| fun _ ->
            testPartialEvalUnrollsLoop "tests/opt-partial-eval/pass/027-local-mutable-assignment-in-loop.hyg"
        testCase "do-while final body value" <| fun _ ->
            testPartialEvalUnrollsLoop "tests/opt-partial-eval/pass/028-do-while-final-body-value.hyg"
    ]
    testList "opt-partial-eval-captured-mutable" [
        testCase "captured by recursive function" <| fun _ ->
            testPartialEvalPreservesCapturedMutable
                "tests/opt-partial-eval/residual/026-recursive-function-captures-mutable-state.hyg"
        testCase "captured by lambda" <| fun _ ->
            testPartialEvalPreservesCapturedMutable
                "tests/opt-partial-eval/residual/029-mutable-captured-by-lambda.hyg"
    ]
    testList "opt-partial-eval-pointer-collections" [
        testCase "read-only array projection" <| fun _ ->
            testPartialEvalFoldsPrintedInt
                "tests/opt-partial-eval/pass/031-read-only-array-projection.hyg" 8
        testCase "read-only array length" <| fun _ ->
            testPartialEvalFoldsPrintedInt
                "tests/opt-partial-eval/pass/037-read-only-array-length.hyg" 3
        testCase "read-only array slice projection" <| fun _ ->
            testPartialEvalFoldsPrintedInt
                "tests/opt-partial-eval/pass/038-read-only-array-slice-projection.hyg" 7
        testCase "read-only union match" <| fun _ ->
            testPartialEvalFoldsPrintedInt
                "tests/opt-partial-eval/pass/032-read-only-union-match.hyg" 44
        testCase "read-only union unit branch" <| fun _ ->
            testPartialEvalFoldsPrintedInt
                "tests/opt-partial-eval/pass/039-read-only-union-unit-branch.hyg" 0
        testCase "read-only union array payload" <| fun _ ->
            testPartialEvalFoldsPrintedInt
                "tests/opt-partial-eval/pass/040-read-only-union-array-payload.hyg" 8
    ]
]


/// Run the tests according to command line options
let run (opts: CmdLine.TestOptions): int =
    let argsDebug = if opts.Verbose then ["--debug"] else []
    ParserConfig.ParserOption.Succinct <- opts.Succinct
    let argsFilter = match opts.Filter with
                     | null -> []
                     | f -> ["--filter"; $"tests.%s{f}"]
    let args = argsDebug @ argsFilter
    Expecto.Tests.runTestsWithCLIArgs [] (Array.ofList args) tests
