# Blocks that end a statement, or an arm

**Clause**: the Rust Reference 1.101.0, statement.expr.restriction-semicolon and the grammar of `ExpressionStatement`, `Statements` and `MatchArms`; the FLS of Dec 18 2026, the grammar of `ExpressionWithBlock`.

**What the text says.** “An expression that consists of only a block expression or control flow expression, if used in a context where a statement is permitted, can omit the trailing semicolon. This can cause an ambiguity between it being parsed as a standalone statement and as a part of another expression; in this case, it is parsed as a statement.” So `if a { 1 } else { 2 } - 1` is a statement with `-1` behind it. Where there is no ambiguity, for nothing else begins with the sign, the block would be an operand: `{ 1 } + 1;`, `{ 1 } == { 1 };`, `{ 1 } as usize`, `{ x } = 2;`. And of the arms of a `match` the text says nothing: its grammar tries `ExpressionWithoutBlock` first, so that `1 => { 2 } - 1,` has a difference.

**What `rustc` 1.101.0 does.** A block at the beginning of a statement, of the last expression of a block, or of an arm ends there, whatever comes next, but for `.` and `?`:

| Program | Answer |
|---|---|
| `{ 1 } + 1;`, `{ 1 } + 1` at the end of a block | refused: leading `+` is not supported |
| `{ 1 } == { 1 };`, `{ 1 } as usize;`, `{ x } = 2;` | refused: an expression was expected |
| `{ [1] }[0];`, `{ g }();` | two statements |
| `1 => { 2 } - 1,`, `_ => { 1 } + 1` | refused: a pattern was expected |
| `1 => { 2 } -1 => 4,` | two arms |
| `{ 1i32 }.count_ones() + 1;`, `1 => { 2i32 }.count_ones() + 1,`, `{ Some(1) }?;` | one expression |

The same goes for `if`, `match`, loops, `unsafe` and `const` blocks, blocks with a label, and macros with braces. An `async` block is no such block: `async { 1 } let x = 1;` is refused. That is what the Reference's grammar has, where `AsyncBlockExpression` is an `ExpressionWithoutBlock`; in the FLS it is an `ExpressionWithBlock`, which needs no semicolon.

**What the transcription does.** What `rustc` does: in these three places a block goes on with `.` and `?` only (`beginsStatement` in `Rust/Syntax/Ready.lean`, `grow` in `Rust/Syntax/Parse.lean`). `async` blocks are as in the Reference.

**Known elsewhere.** Not searched yet.
