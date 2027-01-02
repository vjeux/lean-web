# Keywords as the names of metavariables

**Clause**: the Rust Reference 1.101.0, lex.keywords.strict.intro, lex.keywords.reserved.intro and the production `MacroMatch` (macro.decl.syntax).

**What the text says.** Strict keywords “cannot be used as the names of: … Macro placeholders”, and reserved ones “have the same restrictions”. The production takes them: `` `$` ( IDENTIFIER_OR_KEYWORD _except `crate`_ | RAW_IDENTIFIER ) `:` MacroFragSpec ``.

**What `rustc` 1.101.0 does.**

| Program | Answer |
|---|---|
| `macro_rules! m { ($fn:ident, $self:ident) => { struct $fn; struct $self; } } m!(S, T);` | taken |
| `macro_rules! m { ($abstract:ident) => { struct $abstract; } } m!(S);` | taken |
| `macro_rules! m { ($crate:ident) => {} }` | taken |
| The same with `m!(S);` | refused: no rule expects `S` |

**What the transcription does.** The same: each keyword but `crate` can be one, as the production says, and `$crate:ident` binds nothing: it is three tokens, of which the first is a `$crate` that only another macro can have written ([rust-repetitions-in-macros](rust-repetitions-in-macros.md)).

**Known elsewhere.** Not searched yet.
