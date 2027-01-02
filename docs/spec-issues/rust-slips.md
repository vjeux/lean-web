# Names and signs that lead nowhere in Rust's texts

**Clause**: the FLS at its commit of Dec 18 2026, its sections on expressions, types, attributes, functions, generics, patterns, macros and inline assembly; the Rust Reference as the release 1.101.0 has it, names.scopes.self.def-scope and its appendix on the ambiguity of macros.

**What the texts say.** Eight names of the FLS are written in a way in which nothing has them, and its notation is used for what it has no form for. Each is found by the reader, which looks up every name. Six sentences of its chapter on macros say something else than the Reference, and `rustc` does as the Reference says.

| Where | What is there | What is read |
|---|---|---|
| FLS, `expressions.rst`, the production `BitExpression` | `BitXOrExpression`, a name that no production has | `BitXorExpression`, the production for that operator |
| FLS, fls_DSy7bPKGzyov | the term "associated type alias" | "associated type" |
| FLS, fls_s9a36zsrfqew | "dynamically-sized type" | "dynamically sized type", as the glossary has it |
| FLS, fls_nuFAwLHOdQBx | "floating point type" | "floating-point type" |
| FLS, fls_QZWTS0Giy3I3 | "if-let expression", once in a paragraph that has it right three times | "if let expression" |
| FLS, fls_nLBhw2w6uznH | "inline assembly arguments" in the singular's place | "inline assembly argument" |
| FLS, fls_o9p8fa8zhe15 | "auto-dereferencing", which nothing defines | a word like others |
| FLS, fls_h8yepgchjxv9 | "main function", which nothing defines; its chapter on programs calls that the program entry point | a word like others |
| FLS, `ExplicitRegisterName` and the names of registers | `[$$0$$-$$31$$]`: a set is one character (its section on the syntax notation), and 31 is none | a number in decimal digits from the first to the last |
| FLS, eight blocks of syntax in `expressions.rst`, `generics.rst` and `patterns.rst` | programs in Rust, which the directive for examples is for | examples |
| FLS, blocks of syntax | `\n` is a line feed in a set of characters (`LineComment`) and two signs in an escape (`ByteEscape`) | so, by where it stands |
| Reference, names.scopes.self.def-scope | the link of "enum" leads to `../items/enumerations.mdr` | `../items/enumerations.md` |
| Reference, macro.ambiguity.sets.def.follow.type-first | `>` and `>>` among the tokens that can begin a type | `<` and `<<`, by which a qualified path begins |
| Reference, macro.ambiguity.sets.def.follow.pat | `\|` may follow `pat` | only before the 2021 edition, as macro.decl.follow-set.edition2021 says |
| FLS, fls_ePyoTeJJ11N0 | `|` may follow `pat` | only before the 2021 edition, as macro.decl.follow-set.edition2021 says |
| FLS, fls_NBbygZwUxjFp | a metavariable of the kind `block` may follow `vis` | one of the kind `path`, as macro.decl.follow-set.token-vis says, and `rustc` refuses `block` |
| FLS, fls_k00bck2k8tde | `expr` takes no underscore expression and no const block expression | from the 2024 edition on it takes both, as macro.decl.meta.edition2024 says |
| FLS, fls_xvemyqj5gc6g | a function-like macro may give "zero or more patterns" in the place of one | one, as for declarative macros: `rustc` refuses none |
| FLS, fls_pf0qrz5nadl2 | `ident` requires a pure identifier, which no keyword is | a keyword too, as macro.decl.meta.specifier says: `macro_rules! m { ($x:ident) => {}; } m!(fn);` is taken by `rustc` |
| FLS, fls_o2exsai4m0gy | around a repetition that can come zero times, the preceding pattern must be able to follow the succeeding one | the succeeding one must be able to follow the preceding one, as fls_UIlj6Csow81w and macro.decl.follow-set.repetition say |

**What the transcription does.** `subprojects/rust/crates/rust-texts` has the names and the notation with their places (`SLIPS` of `fls.rs` and `reference.rs`), and stops at any other name that leads nowhere. What the rows on macros say is done in `Rust/Macro/Follow.lean`, `Rust/Macro/Match.lean` and `Rust/Written/Macros.lean`, as the last column has it.

**Known elsewhere.** Not searched yet.
