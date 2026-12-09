// hyggec - The didactic compiler for the Hygge programming language.
// Copyright (C) 2026 Technical University of Denmark
// Author: Adrian Zvizdenco <s204683@dtu.dk>
// Released under the MIT license (see LICENSE.md for details)

/// Shared helpers for compiler tests.
module TestUtils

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
