# Optional Type Annotations on `Let` and `LetMut` Binders Instead of Dedicated `LetT` AST Node

We unify immutable `Let` and `LetT` into a single `Let` AST node carrying an optional `PretypeNode`, and add
the same optional `PretypeNode` to `LetMut` (removing `LetT`). While having explicit typing and reduction rules
— as well as separate parser grammar productions — for annotated vs. unannotated bindings is clear and natural,
that distinction does not require dedicated AST variants or separate lexer tokens. Representing the annotation
as `Option<PretypeNode>` on both `Let` and `LetMut` keeps immutable and mutable binders symmetric, eliminates
a duplicated AST case across all compiler phases, consolidates `letTyper` and `letTypeAnnotTyper` into one
function (still branching explicitly on `Some` vs. `None`), and aligns directly with `ANFDef.Pretype`.

## Considered Options

- **Add `Option<PretypeNode>` to `LetMut` only (keep `Let` and `LetT`)**: Smaller initial diff, but leaves
  an asymmetric AST where immutable binders use two cases (`Let`/`LetT`) while mutable binders use an
  optional field (`LetMut`).
- **Single unified `Let` with `isMutable: bool` and `Option<PretypeNode>`**: Smallest AST, but forces every
  phase that treats mutable and immutable binders differently (heap promotion, interpreter mutables map,
  partial evaluation, ANF copy propagation) to guard on a boolean flag rather than distinct pattern-match cases.
- **Add a separate `LetMutT` case**: Duplicates every `LetMut` arm across all compiler phases and runs counter
  to the goal of reusing the same AST structure.

## Consequences

- `LetRec` keeps a mandatory `PretypeNode` since recursive lambda signatures cannot be inferred.
- In `RISCVCodegen`, named-function closure conversion matches any immutable `Let(name, _, Lambda ..., scope)`
  (annotated or unannotated), while `LetMut` always takes the mutable/heap-promotion path.
- Captured-mutable heap promotion must resolve the binding's declared type from its optional `PretypeNode`
  (falling back to `init.Type` when `None`) rather than assuming `init.Type`, so subtype-widened mutable
  closures remain type-safe.
- `PrettyPrinter` labels optional pretypes as `"Type Annotation"` (per `GLOSSARY.md`), and `ANF` preserves the
  optional pretype in `ANFDef.Pretype`.
