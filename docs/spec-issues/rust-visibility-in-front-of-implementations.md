# `pub` in front of an implementation

**Clause**: the Rust Reference 1.101.0, the grammar of `VisItem`; the FLS of Dec 18 2026, the grammar of `ItemWithVisibility`.

**What the texts say.** Both grammars let a visibility stand in front of every item, an implementation and an external block among them, and nothing says that it is refused there. Of the items of traits, of enum variants, of macros and of their invocations the Reference says so each time (items.traits.associated-visibility, items.enum.variant-visibility, macro.invocation.item-statement).

**What `rustc` 1.101.0 does.**

| Program | Answer |
|---|---|
| `pub impl S {}`, `pub(crate) impl S {}`, `pub impl T for S {}` | E0449: “visibility qualifiers are not permitted here” |
| `pub unsafe extern "C" {}` | E0449 |
| `macro_rules! m { ($v:vis $n:ident) => { $v impl $n {} } } m!(S);` | taken: a `vis` with nothing in it |

**What the transcription does.** The same. It refuses by the names of the two productions, items.impl.syntax and items.extern.syntax (`collectOne` in `Rust/Names/Expand.lean`).

**Known elsewhere.** Not searched yet.
