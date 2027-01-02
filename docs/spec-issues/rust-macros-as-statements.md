# What a macro may write in the place of a statement

**Clause**: the Rust Reference 1.101.0, macro.invocation.intro, macro.invocation.item-statement, statement.expr and macro.decl.transcription.

**What the text says.** A macro can stand in the place of “expressions and statements”, and its invocation is replaced with what it has written. “When used as an item or a statement, the MacroInvocationSemi form is used where a semicolon is required at the end when not using curly braces.” It doesn’t say what such an invocation is at the end of a block, where both an expression and a statement can stand, nor what becomes of a value that a macro in the middle of a block gives, nor whether tokens may be left over.

**What `rustc` 1.101.0 does.** `m` writes `let x = 1; x` in the first five lines.

| Program | Answer |
|---|---|
| `fn f() -> i32 { m!{} }` | taken: statements, and the last expression is the value of the block |
| `fn f() -> i32 { m!() }` | refused: with these brackets it’s an expression there, and `let` begins none |
| `fn f() { m!(); }` | taken, and the value is thrown away |
| `fn f() -> i32 { m!{} 2 }` | E0308: in the middle of a block the value has to be `()`, as that of a block would |
| `n` writes `m!()`, and `fn f() -> i32 { n!{} }` | taken: the last invocation of what was written in the place of statements can write some itself |
| `n` writes `1;`, and `let y = n!();` or `n!() + n!()` | a lint that refuses by default, “trailing semicolon in macro used in expression position”: without it `n!()` is `1` |
| `n` writes `1;;` or `;`, and `let y = n!();` | refused |
| `n` writes `1 2`, and `let y = n!();` | refused: more than an expression |
| `n` writes nothing, and `let y = n!();` or `fn f() { n!() }` | refused: no expression |
| `n` writes nothing, and `n!();` or `n!{}` | taken |
| `n` gets `m!()` as its `$s:stmt`, and writes `$s;` | taken, and `m` writes statements |
| `n` gets `m!()` as its `$e:expr`, and writes `$e;` | taken, and `m` writes statements, whose variables are there behind it |
| the same, and `n` writes `$e` without the semicolon, or `$e + 1;` | refused: `let` begins no expression |

**What the transcription does.** The same, and what only a lint refuses is taken (`gather`, `advance` and `readAs` in `Rust/Written/Blocks.lean` and `Rust/Written/Macros.lean`).

**Known elsewhere.** Not searched yet.
