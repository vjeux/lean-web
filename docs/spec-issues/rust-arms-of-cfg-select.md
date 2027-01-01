# What an arm of `cfg_select!` holds

**Clause**: the Rust Reference 1.101.0, cfg.cfg_select.syntax, cfg.cfg_select.braces, cfg.cfg_select.well-formed.

**What the text says.** An arm is a predicate, `=>`, and one of three things: `{`, one TokenTree and `}`; an ExpressionWithBlockNoAttrs; or an ExpressionWithoutBlockNoAttrs, behind which a comma has to stand in front of the next arm. So the braces would have exactly one tree of tokens, which even the text's own example doesn't have, whose arms are whole functions. An expression that begins with a block could go on with any operator, for the third way takes it then.

**What `rustc` 1.101.0 does.**

| Program | Answer |
|---|---|
| `fn f() -> i32 { cfg_select! { unix => { 1 + 2 } _ => { 3 + 4 } } }`, `fn f() { cfg_select! { unix => {} _ => {} } }` | taken: any number of trees |
| `fn f() -> i32 { cfg_select! { unix => if true { 1 } else { 2 } + 1, _ => 2 } }`, `fn f() -> i32 { cfg_select! { unix => match 1 { _ => 1 } - 1, _ => 2 } }` | refused |
| `fn f() -> u32 { cfg_select! { unix => if true { 1i32 } else { 2 }.count_ones() + 1, _ => 2 } }` | taken |

“Each right-hand side must be a syntactically valid expansion for the position in which the macro is invoked”, also those that aren't taken. That isn't asked of the rules of a macro that such an arm defines:

| Program | Answer |
|---|---|
| `cfg_select! { unix => { fn f() {} } _ => { fn } }` | refused, as the text says |
| `cfg_select! { unix => { fn f() {} } _ => { macro_rules! m { $ } } }` | taken |

**What the transcription does.** The same (`armsOf` and `select` in `Rust/Names/Load.lean`): there is any number of trees in the braces, and an expression that begins with a block ends with it as a statement does, but for `.` and `?` ([rust-blocks-that-end-statements](rust-blocks-that-end-statements.md)).

**Known elsewhere.** Not searched yet.
