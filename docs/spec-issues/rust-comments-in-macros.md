# Comments that are documentation, in macros

**Clause**: the Rust Reference 1.101.0, comments.doc.attributes, macro.decl.syntax and macro.decl.transcription.intro; the FLS of Dec 18 2026, fls_40xq8Ri1OMZZ.

**What the texts say.** `/// Foo` turns into `#[doc=" Foo"]`, and the FLS says so of the tokens that an invocation gives to a macro. Neither says which kind of string literal stands there, nor what such a comment means in a matcher.

**What `rustc` 1.101.0 does.** In an invocation it is a raw string, and in a matcher it is nothing:

| Program | Answer |
|---|---|
| `macro_rules! m { ($(#[$a:meta])* $b:ident) => { $(#[$a])* struct $b; } } m!(/** x */ A);` | taken |
| `macro_rules! m { (#[doc = r" a "] b) => {}; } m!(/** a */ b);` | taken |
| `macro_rules! m { (#[doc = " a "] b) => {}; } m!(/** a */ b);` | refused: “no rules expected `r" a "`” |
| `macro_rules! m { (a /** a */ b) => {}; } m!(a b);` | taken |
| `macro_rules! m { (a /** a */ b) => {}; } m!(a /** a */ b);` | refused: “no rules expected `#`” |
| `macro_rules! m { ($(/** a */)*) => {}; }` | refused: “repetition matches empty token tree” |

**What the transcription does.** The same (`undocumented` in `Rust/Syntax/Input.lean`, `withoutComments` in `Rust/Macro/Rules.lean`).

**Known elsewhere.** Not searched yet.
