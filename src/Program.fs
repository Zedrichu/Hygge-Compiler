// hyggec - The didactic compiler for the Hygge programming language.
// Copyright (C) 2023 Technical University of Denmark
// Author: Alceste Scalas <alcsc@dtu.dk>
// Released under the MIT license (see LICENSE.md for details)

/// Entry point of the Hygge compiler program, including the main function.
module Main

open ParserConfig
/// Tokenize the given file with the given options, and print the result on the
/// terminal. Return 0 in case of success, non-zero otherwise.
let internal tokenize (opt: CmdLine.TokenizerOptions): int =
    Log.setLogLevel opt.LogLevel
    if opt.Verbose then Log.setLogLevel Log.LogLevel.debug
    Log.debug $"Parsed command line options:%s{Util.nl}%O{opt}"
    match (Util.lexFile opt.File) with
    | Error(msg) ->
        Log.error $"%s{msg}"; 1 // Non-zero exit code
    | Ok(tokens) ->
        Log.info "Lexing succeeded."
        printfn $"%A{tokens}"
        0 // Success!


/// Parse the given file with the given options, and print the result on the
/// terminal. Return 0 in case of success, non-zero otherwise.
let internal parse (opt: CmdLine.ParserOptions): int =
    Log.setLogLevel opt.LogLevel
    if opt.Verbose then Log.setLogLevel Log.LogLevel.debug
    ParserOption.Succinct <- opt.Succinct
    Log.debug $"Parsed command line options:%s{Util.nl}%O{opt}"
    match (Util.parseFile opt.File) with
    | Error(msg) ->
        Log.error $"%s{msg}"; 1 // Non-zero exit code
    | Ok(ast) ->
        Log.info "Lexing and parsing succeeded."
        if opt.ANF then
            Log.debug $"Parsed AST:%s{Util.nl}%s{PrettyPrinter.prettyPrint ast}"
            Log.debug $"Transforming AST into ANF"
            let anf = ANF.transform ast
            // Function to verify ANF
            ANF.verifyANF anf
            printf $"%s{PrettyPrinter.prettyPrint anf}"
        else
            printf $"%s{PrettyPrinter.prettyPrint ast}"
        0 // Success!


/// Parse and type-check the given file with the given options, and print the
/// result on the terminal. Return 0 in case of success, non-zero otherwise.
let internal typecheck (opt: CmdLine.TypecheckerOptions): int =
    Log.setLogLevel opt.LogLevel
    if opt.Verbose then Log.setLogLevel Log.LogLevel.debug
    Log.debug $"Parsed command line options:%s{Util.nl}%O{opt}"
    match (Util.parseFile opt.File) with
    | Error(msg) ->
        Log.error $"%s{msg}"; 1 // Non-zero exit code
    | Ok(ast) ->
        Log.info "Lexing and parsing succeeded."
        match (Typechecker.typecheck ast) with
        | Error(typErrs) ->
            for posErr in typErrs do
                Log.error (Util.formatMsg posErr)
            1 // Non-zero exit code
        | Ok(tast) ->
            Log.info "Type checking succeeded."
            printf $"%s{PrettyPrinter.prettyPrint tast}"
            0 // Success!


/// Utility function that runs the Hygge interpreter.
let internal doInterpret (ast: AST.Node<'E,'T>) (verbose: bool): int =
    Log.info "Starting the interpreter."
    let expr = Interpreter.interpret ast verbose
    if (Interpreter.isStuck expr) then
        Log.error $"Reached stuck expression:%s{Util.nl}%s{PrettyPrinter.prettyPrint expr}"
        1 // Non-zero exit code
    else
        Log.info $"Program reduced to value:%s{Util.nl}%s{PrettyPrinter.prettyPrint expr}"
        0 // Success!


/// Run the Hygge interpreter with the given options, and return the exit code
/// (zero in case of success, non-zero in case of error).
let rec internal interpret (opt: CmdLine.InterpreterOptions): int =
    Log.setLogLevel opt.LogLevel
    if opt.Verbose then Log.setLogLevel Log.LogLevel.debug
    ParserOption.Succinct <- opt.Succinct
    Log.debug $"Parsed command line options:%s{Util.nl}%O{opt}"
    SourceRepository.repository.AddFileIntepreter(opt.File)
    match (Util.parseFile opt.File) with
    | Error(msg) ->
        Log.error $"%s{msg}"; 1 // Non-zero exit code
    | Ok(ast) ->
        Log.info "Lexing and parsing succeeded."
        if (not opt.Typecheck) then
            Log.info "Skipping type checking."
            if opt.ANF then
                Log.debug $"Parsed AST:%s{Util.nl}%s{PrettyPrinter.prettyPrint ast}"
                Log.debug $"Transforming AST into ANF"
                let anf = ANF.transform ast
                // Function to verify ANF
                ANF.verifyANF anf
                doInterpret anf (opt.LogLevel = Log.LogLevel.debug || opt.Verbose)
            else
                doInterpret ast (opt.LogLevel = Log.LogLevel.debug || opt.Verbose)
        else
            Log.info "Running type checker (as requested)."
            match (Typechecker.typecheck ast) with
            | Error(typErrs) ->
                for pos, errMsg in typErrs do
                    Log.error $"%s{opt.File}:%d{pos.LineStart}: %s{errMsg}"
                1 // Non-zero exit code
            | Ok(tast) ->
                Log.info "Type checking succeeded."
                if opt.ANF then
                    Log.debug $"Parsed and typed AST:%s{Util.nl}%s{PrettyPrinter.prettyPrint tast}"
                    Log.debug $"Transforming AST into ANF"
                    let anf = ANF.transform tast
                    doInterpret anf (opt.LogLevel = Log.LogLevel.debug || opt.Verbose)
                else
                    doInterpret tast (opt.LogLevel = Log.LogLevel.debug || opt.Verbose)


/// Disjoint union type that represents the optimization level for the compiler.
/// The levels are:
/// - None: No optimization (default)
/// - Peephole: Peephole optimization (level 1)
/// - PartialEval: Partial evaluation optimization on the typed AST (level 2)
/// - CP_CSE: ANF optimizations (Copy Propagation and Common Subexpression Elimination) (level 3)
/// - PreCodegen: Pre-codegen optimizations (level 4 === level 2 + level 3)
/// - All: All optimizations (level 5 === level 1 + level 4)
type OptimizationLevel =
    | None = 0u
    | Peephole = 1u
    | PartialEval = 2u
    | CP_CSE = 3u
    | PreCodegen = 4u
    | All = 5u
type OptimizationPass =
    | PartialEvaluation
    | CopyPropagationCSE
    | Peephole


let parseOptimizationLevel (value: uint) =
    if value <= 5u then
        Ok (LanguagePrimitives.EnumOfValue<uint32, OptimizationLevel>(value))
    else
        Error $"Invalid optimization level: {value}. Valid levels are 0-5."


/// Map the optimization level to the corresponding list of optimization passes
let mapLevelToPasses (level: OptimizationLevel): OptimizationPass list =
    match level with
    | OptimizationLevel.None        -> []
    | OptimizationLevel.Peephole    -> [Peephole]
    | OptimizationLevel.PartialEval -> [PartialEvaluation]
    | OptimizationLevel.CP_CSE      -> [CopyPropagationCSE]
    | OptimizationLevel.PreCodegen  -> [PartialEvaluation; CopyPropagationCSE]
    | OptimizationLevel.All         -> [PartialEvaluation; CopyPropagationCSE; Peephole]
    | _ -> failwith $"Invalid optimization level: %d{int level}"


/// Auxiliary function that attempts to compile the assembly code in the given
/// filename, and returns Ok (with the compiled assembly code) or Error.
let internal generateAsm (filename: string)
                         (anf: bool) (maxRegisters: uint)
                         (optimize: uint): Result<RISCV.Asm, unit> =
    SourceRepository.repository.AddFileAsm(filename)
    match (Util.parseFile filename) with
    | Error(msg) ->
        Log.error $"%s{msg}"
        Error()
    | Ok(ast) ->
        Log.info "Lexing and parsing succeeded."
        match (Typechecker.typecheck ast, parseOptimizationLevel optimize) with
        | Error(typErrs), _ ->
            for posErr in typErrs do
                Log.error (Util.formatMsg posErr)
            Error()
        | _, Error(msg) ->
            Log.error $"%s{msg}"
            Error()
        | Ok(tast), Ok(optLevel) ->
            Log.info "Type checking succeeded."
            let optPasses = mapLevelToPasses optLevel
            let tast =
                if List.contains PartialEvaluation optPasses then
                    Log.debug $"Performing partial evaluation on the typed AST"
                    let tast = PartialEvaluation.optimize tast
                    Log.debug $"%s{PrettyPrinter.prettyPrint tast}"
                    Log.info "Partial evaluation optimization succeeded."
                    tast
                else
                    tast
            let anf = anf || List.contains CopyPropagationCSE optPasses
            let asm =
                if anf then
                    Log.debug $"Transforming AST into ANF"
                    let anf =
                        if (List.contains CopyPropagationCSE optPasses) then
                            ANF.optTransform tast
                        else
                            ANF.transform tast
                    let registers =
                        if (maxRegisters >= 3u) && (maxRegisters <= 18u) then
                            maxRegisters
                        else if maxRegisters = 0u then
                            18u // Default
                        else
                            failwith $"The number of registers must be between 3 and 18 (got %d{maxRegisters} instead)"
                    Log.info "Administrative Normal Form (ANF) transformation succeeded."
                    ANFRISCVCodegen.codegen anf registers
                else
                    RISCVCodegen.codegen tast
            /// Assembly code after optimization (if enabled)
            let asm2 = if (List.contains Peephole optPasses)
                           then Peephole.optimize asm
                           else asm
            Ok(asm2)


/// Run the Hygge compiler with the given options, and return the exit code
/// (zero in case of success, non-zero in case of error).
let internal compile (opt: CmdLine.CompilerOptions): int =
    Log.setLogLevel opt.LogLevel
    if opt.Verbose then Log.setLogLevel Log.LogLevel.debug
    ParserOption.Succinct <- opt.Succinct
    Log.debug $"Parsed command line options:%s{Util.nl}%O{opt}"

    match (generateAsm opt.File opt.ANF opt.Registers opt.Optimize) with
    | Ok(asm) ->
        match opt.OutFile with
        | Some(f) ->
            try
                System.IO.File.WriteAllText(f, asm.ToString())
                0 // Success!
            with e ->
                Log.error $"Error writing file %s{f}: %s{e.Message}"
                1 // Non-zero exit code
        | None ->
            printf $"%O{asm}"
            0 // Success!
    | Error() ->
        1 // Non-zero exit code


/// Compile and launch RARS with the compilation result, using the given
/// options.  Return 0 in case of success, and non-zero in case of error.
let internal launchRARS (opt: CmdLine.RARSLaunchOptions): int =
    Log.setLogLevel opt.LogLevel
    if opt.Verbose then Log.setLogLevel Log.LogLevel.debug
    ParserOption.Succinct <- opt.Succinct
    Log.debug $"Parsed command line options:%s{Util.nl}%O{opt}"

    match (generateAsm opt.File opt.ANF opt.Registers opt.Optimize) with
    | Ok(asm) ->
        let exitCode = RARS.launch (asm.ToString()) true
        exitCode
    | Error() ->
        1 // Non-zero exit code


/// The compiler entry point.  Must return zero on success, non-zero on error.
[<EntryPoint>]
let main (args: string[]): int =
    match (CmdLine.parse args) with
    | CmdLine.ParseResult.Error(exitCode) -> exitCode // Non-zero exit code
    | CmdLine.ParseResult.Tokenize(opts) -> tokenize opts
    | CmdLine.ParseResult.Parse(opts) -> parse opts
    | CmdLine.ParseResult.Typecheck(opts) -> typecheck opts
    | CmdLine.ParseResult.Interpret(opts) -> interpret opts
    | CmdLine.ParseResult.Compile(opts) -> compile opts
    | CmdLine.ParseResult.RARSLaunch(opts) -> launchRARS opts
    | CmdLine.ParseResult.Test(opts) -> Test.run opts
