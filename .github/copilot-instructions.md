# Hyggec Project - Copilot Setup

## Project Overview
The application is a compiler for the custom Hygge programming language, implemented in F# and .NET. It is designed
for educational purposes in the DTU Compiler Construction course. The compiler supports various phases of compilation,
including lexing, parsing, type checking, interpretation, code generation, and optimizations, targeting RISC-V assembly.
The RISC-V code generation is facilitated through the RARS simulator, which is included in the project library as a
`.jar` file.

- **Language/Framework**: Hygge (compiled with F#/.NET)
- **Purpose**: Didactic & comprehensive compiler for DTU Compiler Construction course
- **Target**: RISC-V assembly generation & various compilation phases (lexer, parser, typechecker, interpreter, codegen, optimisations)

## Build & Test Commands
```bash
# Build the project
dotnet build

# Clean build artifacts
dotnet clean

# Run the full test suite
./hyggec test

# Run specific test categories
./hyggec test --filter lexer        # Lexer tests only
./hyggec test --filter parser       # Parser tests only
./hyggec test --filter typechecker  # Typechecker tests only
./hyggec test --filter interpreter  # Interpreter tests only
./hyggec test --filter codegen      # Code generation tests
./hyggec test --filter codegen-anf  # ANF code generation tests

# Compile and run Hygge programs
./hyggec compile examples/helloworld.hyg
./hyggec interpret examples/helloworld.hyg
./hyggec interpret --typecheck examples/helloworld.hyg

# Code generation options
./hyggec compile --output-anf examples/helloworld.hyg    # Use ANF transformation
./hyggec compile --no-peephole examples/helloworld.hyg   # Disable optimizations
```

## Tech Stack & Dev Tools
- **.NET Version**: 9.0.200
- **Java Version**: OpenJDK 23.0.1 (for RARS simulator)
- **Test Framework**: Expecto
- **Parser Generator**: FsLex/FsYacc

## Project Structure
- `src/`: Compiler source code (lexer, parser, interpreter, typechecker, codegen, optimisations)
- `examples/`: Sample Hygge programs
- `tests/`: Comprehensive test suites for each compiler phase
- `lib/rars.jar`: RISC-V assembler and runtime simulator
