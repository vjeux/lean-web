# A `+` behind a type that has one bound

**Clause**: the Rust Reference 1.101.0, type.name.parenthesized.intro, `TypeNoBounds`, `TypeCastExpression`, `ClosureExpression`.

**What the text says.** Where a list of bounds would be unclear, its production has `TypeNoBounds`, which takes `dyn A` and leaves a `+` for what comes behind: “the `+` operator for type boundaries within a reference type is unclear where the boundary applies, so the use of parentheses is required.” Behind the type of a cast only an operator can follow, so nothing is unclear there. And behind the `->` of a closure there is such a type, too.

**What `rustc` 1.101.0 does.** It looks at the `+` itself, and not at what is behind it.

| Program | Answer |
|---|---|
| `#[cfg(windows)] fn f() { 1 as dyn T + 1; }`, and the same with `impl T`, `&dyn T` and with `+=` | refused: “ambiguous `+` in a type”, though the grammar reads it as a sum |
| `#[cfg(windows)] fn f() { 1 as dyn T - 1; }`, `1 as T + 1`, `1 as (dyn T) + 1` | taken |
| `#[cfg(windows)] fn f(x: &dyn A + B) {}`, and the same behind `*const` and behind the `->` of a function pointer | refused, as the text says |
| `#[cfg(windows)] fn f() { \|\| -> dyn A + B { 1 }; }` | taken, though `dyn A + B` is no `TypeNoBounds` |

**What the transcription does.** The same: no `+` comes behind a type with one bound (`noPlus` in `Rust/Syntax/Library.lean`), and a closure has a whole `Type` behind its `->`.

**Known elsewhere.** Not searched yet.
