# A `$` by itself in a macro

**Clause**: the Rust Reference 1.101.0, macro.decl.transcription.syntax and macro.decl.syntax.

**What the text says.** “The character `$` cannot be matched or transcribed literally.” The production `MacroMatch` has no `$` by itself either. A transcriber is a tree of any tokens, so there the sentence alone forbids one.

**What `rustc` 1.101.0 does.** It takes a `$` that is the last token of its tree, and matches and writes it like any other token.

| Program | Answer |
|---|---|
| `macro_rules! m { ($) => {}; } m!($);` | taken |
| `macro_rules! m { ([$] a) => {}; } m!([$] a);` | taken |
| `macro_rules! n { ($) => { struct S; }; } macro_rules! m { () => { n!($); }; } m!();` | taken, and there is an `S` |
| `macro_rules! m { ($+) => {}; }` | refused: “expected identifier, found `+`” |
| `macro_rules! m { () => { $1 }; }`, `{ $[a] }`, `{ $(a) }` | refused |
| `macro_rules! m { () => { $$ }; }` | E0658: it belongs to a feature that isn’t stable |

**What the transcription does.** The same: a `$` in front of a closing bracket is a token like others (`ruleOf` in `Rust/Syntax/Words.lean`, `transcribersOf` in `Rust/Macro/Rules.lean`), and another one breaks macro.decl.syntax in a matcher and macro.decl.transcription.syntax in a transcriber.

**Known elsewhere.** Not searched yet.
