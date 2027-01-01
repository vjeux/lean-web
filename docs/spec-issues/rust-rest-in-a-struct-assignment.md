# `..` at the end of a struct that is assigned to

**Clause**: the Rust Reference 1.101.0, expr.place-value.assignee, expr.assign.destructure and the grammar of `StructBase`; the FLS of Dec 18 2026, the grammar of `StructExpression`.

**What the text says.** The left side of an assignment can be one of “structs of assignee expressions”, which becomes a struct pattern, and “empty range expressions may be used to ignore certain values”. In a tuple, `..` is such an expression. In a struct expression it is none: the grammar has `..` only with the base behind it, so that `S { a: x, .. } = s` can’t be read.

**What `rustc` 1.101.0 does.**

| Program | Answer |
|---|---|
| `S { a: x, .. } = s;`, `S { .. } = s;`, `(S { a: x, .. }, _) = (s, 3);` | taken: the other fields are ignored |
| `S { a: x, .., } = s;` | refused: nothing may stand behind `..`, not even a comma |
| `S { a: x, ..t } = s;` | refused: “functional record updates are not allowed in destructuring assignments” |
| `let s = S { a: 1, .. };` | E0797: “base expression required after `..`” |

**What the transcription does.** The same: the grammar takes `..` with nothing behind it (`ruleOf` in `Rust/Syntax/Words.lean`), and it is refused wherever it isn’t assigned to, by the name expr.struct.syntax (`exprIn` in `Rust/Written/Items.lean`).

**Known elsewhere.** Not searched yet.
