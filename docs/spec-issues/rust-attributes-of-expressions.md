# Where expressions can have attributes

**Clause**: the Rust Reference 1.101.0, expr.attr.restriction, expr.block.attributes.inner-attributes and expr.match.attributes.inner.

**What the text says.** “Outer attributes before an expression are allowed only in a few specific cases”: before an expression used as a statement, on the elements of arrays, tuples, calls and tuple-like structs, and on the tail expression of a block. Inner ones are allowed in function bodies, in “Loop bodies (`loop`, `while`, and `for`)” and in blocks that stand in the same places. Nothing is said of what a method is called on, nor of the attributes of tools, and the grammar also has outer attributes in front of the `let` of a condition.

**What `rustc` 1.101.0 does.**

| Program | Answer |
|---|---|
| `fn f() { let x = { #![allow(unused)] 1i32 }.count_ones(); }` | taken: what a method is called on can have attributes wherever the call stands |
| `fn f() { let x = { #![cfg(unix)] 1i32 }.count_ones(); }` | refused: “`cfg` is not supported in this position” |
| `fn f() { let x = loop { #![allow(unused)] break 1 }; }` | refused: the body of a loop can have some only where the loop itself could |
| `fn f() { if #[allow(unused)] let 1 = 1 {} }` | refused |
| `fn g(x: i32) {} fn f() { g((#[allow(unused)] 1)); }` | refused: parentheses lead to a place that none of the cases names |
| `macro_rules! m { ($e:expr) => { $e } } fn f() -> i32 { m!(#[allow(unused)] 1) }` | taken: the attribute is judged where the macro has put its expression |
| `macro_rules! m { ($e:expr) => { let x = $e; } } fn f() { m!(#[allow(unused)] 1); }` | refused, for the same reason |
| `fn g() {} fn f() { #[rustfmt::skip] g(); }` | taken |
| `fn g() {} fn f() { #[rustfmt::skip] g() }` | refused: the attribute of a tool needs the semicolon of a statement behind its expression |
| `fn g(x: i32) {} fn f() { g(#[rustfmt::skip] 1); }` | refused |

**What the transcription does.** The same. Whoever reads an expression says where it stands (`Spot` in `Rust/Written/Scope.lean`, `isCompiled` in `Rust/Written/Attributes.lean`), and what is refused breaks expr.attr.restriction or expr.block.attributes.inner-attributes.

**Known elsewhere.** Not searched yet.
