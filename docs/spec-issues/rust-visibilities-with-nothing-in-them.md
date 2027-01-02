# A `vis` with nothing in it at the end of an invocation

**Clause**: the Rust Reference 1.101.0, macro.decl.meta.specifier; the FLS of Dec 18 2026, fls_2zu22efr6ncy.

**What the texts say.** “`vis`: a possibly empty Visibility qualifier.” So `$v:vis` matches nothing, too, and `macro_rules! m { ($v:vis) => {}; } m!();` has a rule that matches. Neither text says that something has to come behind it.

**What `rustc` 1.101.0 does.** Where the tokens of an invocation, or of a pair of brackets in it, are at their end, no `vis` is tried any more.

| Program | Answer |
|---|---|
| `macro_rules! m { ($v:vis) => {}; } m!();` | refused: “unexpected end of macro invocation” |
| `macro_rules! m { (a $v:vis) => {}; } m!(a);` | refused |
| `macro_rules! m { ((a $v:vis) b) => {}; } m!((a) b);` | refused: “no rules expected `)`” |
| `macro_rules! m { (a $(b $v:vis)*) => {}; } m!(a b);` | refused |
| `macro_rules! m { ($v:vis,) => {}; } m!(,);` | taken: a token comes behind it |
| `macro_rules! m { ($v:vis) => {}; () => { struct S; }; } m!();` | taken, by the second rule |

**What the transcription does.** The same: a metavariable is only tried at a token (`step` in `Rust/Macro/Match.lean`), and the invocation breaks macro.decl.transcription.intro.

**Known elsewhere.** Not searched yet.
