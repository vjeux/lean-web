# Attributes in front of an item or a statement that a macro has matched

**Clause**: the Rust Reference 1.101.0, macro.decl.transcription.fragment, items.syntax, statement.syntax.

**What the text says.** What was matched is “an opaque AST of the fragment type” for the next macro. What may stand in front of it where a macro writes it, no text says. By the productions `#[inline] $i` is none for an `$i:item`: an `Item` has its attributes itself, and behind other ones comes a `VisItem` or a `MacroItem`.

**What `rustc` 1.101.0 does.** Attributes go in front of an item or a statement that was matched, and are then its own, before those that it had. Nothing else does.

| Program | Answer |
|---|---|
| `macro_rules! z { ($i:item) => { #[inline] $i } }` with `z!(fn g() {});`, outside and in a body | taken, and the same behind two attributes or a comment of documentation |
| The same with `z!(struct S;);` | refused: `inline` can’t be on a struct |
| `macro_rules! y { ($i:item) => { z!(#[inline] $i); } }`, when `z` has an `$i:item` or an `$i:stmt` | taken: the two are one item for `z`. A matcher with `fn` in it doesn’t match that |
| `($i:item) => { pub $i }`, `unsafe $i` and `const $i` | refused, also when the item has no visibility |
| `($i:item) => { impl S { $i } }` | taken for a function, a constant, a type and an invocation, and refused for another item; in an external block for a function, a static and an invocation |
| `($i:stmt) => { #[allow(unused)] $i; }` with `let x = 1`, `1 + 2`, `struct S;` or `a!()` | taken, though `1 + 2` by itself can have no attributes: it stays one expression |
| `($i:stmt) => { #[allow(unused)] $i }` with `let x = 1` | refused: a `let` needs its semicolon here, and doesn’t without the attribute |

**What the transcription does.** The same: the parser reads such an item or statement as the one that it is, with the attributes in front of its own (`matchedBehind` in `Rust/Syntax/Parse.lean`, `withAttributes` and `itemAs?` in `Rust/Syntax/Words.lean`).

**Known elsewhere.** Not searched yet.
