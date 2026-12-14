# Hygge Compiler

The didactic compiler for the Hygge programming language, covering lexing, parsing, AST decoration, type checking, partial evaluation, ANF transformation, interpretation, and RISC-V code generation.

## Language

### Bindings and Types

**Type Annotation**:
An explicit pretype written on a variable or parameter declaration (**Immutable Binder**, **Mutable Binder**, **Recursive Binder**, or lambda parameter) that specifies the declared type of the binding.
_Avoid_: Type ascription (for declarations)

**Type Ascription**:
An expression operator (`e : T`) that checks and widens the type of an expression to a supertype without introducing a variable binding.
_Avoid_: Type annotation (for expressions)

**Immutable Binder**:
A lexical variable declaration (`let`) whose binding cannot be reassigned within its scope, optionally carrying a **Type Annotation**.
_Avoid_: `LetT`, constant declaration

**Mutable Binder**:
A lexical variable declaration (`let mutable`) whose binding may be reassigned via `<-` within its scope, optionally carrying a **Type Annotation** that governs both initialization and subsequent assignments.
_Avoid_: Mutable variable declaration, `var`

**Recursive Binder**:
A lexical function declaration (`let rec`) whose binding is visible inside its own lambda initializer and requires a mandatory **Type Annotation**.
_Avoid_: Recursive variable

**Heap Promotion**:
The rewrite of a **Mutable Binder** captured by a closure into an **Immutable Binder** pointing to a heap-allocated mutable single-field struct (`value`), typed at the binding's declared type so reassignments inside closures remain visible and type-safe.
_Avoid_: Boxing, ref-cell lifting
