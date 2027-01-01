# `<` behind a cast

**Clause**: the Rust Reference 1.101.0, the grammar of `TypeCastExpression` and `TypePathSegment`.

**What the text says.** A cast is `Expression as TypeNoBounds`, and the generic arguments behind a name are optional. So `a as usize < b` is a comparison, for there is no other way to read it, and `a as usize << b` is a shift.

**What `rustc` 1.101.0 does.** It refuses both: “`<` is interpreted as a start of generic arguments for `usize`, not a comparison”. It takes `a as u32 + 1`, `a as u32 & 1`, `a as bool && b`.

**What the transcription does.** What `rustc` does: behind the name of a type, `<` and `<<` begin its generic arguments, and where these don't come the program is refused (`ruleOf` in `Rust/Syntax/Words.lean`).

**Known elsewhere.** Not searched yet.
