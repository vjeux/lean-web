# Which scopes are outer ones for a name that is imported or expanded

**Clause**: the Rust Reference 1.101.0, names.resolution.expansion.imports.ambiguity.glob-vs-outer and names.resolution.expansion.macros.ambiguity.more-expanded-vs-outer.

**What the text says.** “Names in imports and macro invocations may not be resolved through glob imports when there is another candidate available in an outer scope”, and candidates inside of macro expansions are ambiguous “when they would shadow a candidate for the same name from outside of the first candidate’s macro expansion”. Whether a prelude is such an outer scope it doesn’t say, though names.scopes.prelude.shadow says that “the prelude names may be shadowed by declarations in a module”.

**What `rustc` 1.101.0 does.** Every prelude is one, the one of the language too.

| Program | Answer |
|---|---|
| `mod g { pub mod std { pub struct N; } } use g::*; use std::N;` | E0659, ambiguous with the crate `std` |
| `mod g { pub mod Option { pub struct N; } } use g::*; use Option::N;` | E0659, ambiguous with the standard library’s prelude |
| `mod g { pub mod u8 { pub struct N; } } use g::*; use u8::N;` | refused, “cannot determine resolution for the import” |
| `macro_rules! d { () => { mod std { pub struct N; } } } d!{} use std::N;` | E0659 |
| `macro_rules! d { () => { macro_rules! vec { () => {} } } } d!{} vec!{}` | E0659 |
| `macro_rules! vec { () => {} } vec!{}` | taken |
| `mod g { macro_rules! a { () => {} } pub(crate) use a; } macro_rules! a { () => {} } use g::a; a!{}` | taken: the textual macro, which is no outer one for an import in the same module |
| the same with `mod i { use super::g::a; a!{} }` at its end | E0659 |

**What the transcription does.** The same (`World.candidates` and `World.ambiguity?` in `Rust/Names/Resolve.lean`).

**Known elsewhere.** Not searched yet.
