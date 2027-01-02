# Repetitions in the matchers and the transcribers of macros

**Clause**: the Rust Reference 1.101.0, macro.decl.repetition.fragment, macro.decl.follow-set.repetition, macro.ambiguity.invariant.unseparated-complex-nt, macro.decl.syntax; the FLS of Dec 18 2026, macros.fls_Rdvs8Dz6OUU7 and macros.fls_cz44evkjzv29.

**What the text says.** “A metavariable must appear in exactly the same number, kind, and nesting order of repetitions in the transcriber as it did in the matcher.” For the matcher `$( $i:ident ),*` the transcribers `{ $i }`, `{ $( $( $i )* )* }` and `{ $( $i )+ }` “are all illegal”. “If the repetition can repeat multiple times (`*` or `+`), then the contents must be able to follow themselves”; the appendix on macros says of the same rule that it “is currently unenforced”, and that what is repeated without a separator can’t be empty. The FLS has the rule twice, without saying that nobody enforces it: “If the repeated pattern can appear multiple times, then the repeated pattern must be able to follow itself.”

**What `rustc` 1.101.0 does.**

| Program | Answer |
|---|---|
| `($($x:ident),*) => { stringify!($x) }` | the definition is taken, and each invocation is refused |
| `($x:ident) => { $( $x )* }` | the same |
| `($t:ty; $($x:ident),*) => { $( const $x: $t = 1; )* }` | taken: a variable may stand deeper in the transcriber than in the matcher, and is the same in every round |
| `($($x:ident),*) => { $( $x )+ }` | taken; an invocation that has nothing for `$x` is refused |
| `($($x:ident),*) => { $( $x )? }` | taken, and repeated as often as it was matched, also more than once |
| `($($e:expr)*)` | taken, though `expr` can’t follow `expr` |
| `($()*)`, `($($v:vis)*)`, `($($($a:ident)*)*)` | refused: “repetition matches empty token tree” |
| `($(),*)` | taken, and the production `MacroMatch` of the Reference needs something in it. `m!(,,)` is matched, and `m!()` is refused as ambiguous |
| `($crate:ident)` | taken, and the same production leaves `crate` out. It binds nothing: `$crate`, `:` and `ident` are three tokens like others, and only what another macro has written has a `$crate` |
| `($($v:vis)?)`, `($($(a)*)?)` | refused: “repetition matches empty token tree”, though with `?` no two copies can stand next to each other |
| `$t:ty` on `A + B` in the 2024 edition | matched, though a type needs `dyn` there |

**What the transcription does.** As `rustc`, also with `($(),*)` and `($crate:ident)`, which no production has (`.MacroMatch` in `ruleOf`, `Rust/Syntax/Words.lean`). What a transcriber does with its variables is looked at when it’s transcribed (`transcribe` in `Rust/Macro/Transcribe.lean`), and a repetition without a separator that can be empty breaks macro.ambiguity.invariant.unseparated-complex-nt (`wrongIn` in `Rust/Macro/Follow.lean`).

**Known elsewhere.** Not searched yet.
