# Braces in the head of a loop, an `if` or a `match`

**Clause**: the Rust Reference 1.101.0, expr.struct.brace-restricted-positions and the grammar of `Conditions`, `Scrutinee` and `IteratorLoopExpression`.

**What the text says.** “Struct expressions can’t be used directly in a loop or if expression’s head, or in the scrutinee of an if let or match expression. However, struct expressions can be used in these situations if they are within another expression, for example inside parentheses.” The grammar has `Expression` _except_ `StructExpression`. By both, `if a == S {} {}` compares `a` with `S {}`, for that stands within another expression. And nothing says whether the brace in `for i in 0.. { … }` and in `while break { … }` begins the operand of `..` and `break`, which can be left out, or the body.

**What `rustc` 1.101.0 does.**

| Program | Answer |
|---|---|
| `if a == S {} {}`, `if !S {} {}` | `S` is an expression by itself, and the braces are the body |
| `if a == (S {}) {}`, `if g(S {}) {}` | taken, with the struct |
| `match 1 { _ if a == S {} => {} … }` | taken, with the struct: a guard is no head |
| `for i in 0.. { break; }` | the braces are the body |
| `for i in 0..{ 1 } { }` | the first braces are the body |
| `while break { } { }` | the first braces are the body |
| `if return { } { }` | the first braces are the operand |

**What the transcription does.** What `rustc` does. In such a head no operand is a struct expression unless it stands between brackets, and the operand of `..`, `..=` and `break` doesn’t begin with a brace (`Mode.head` in `Rust/Syntax/Parse.lean`, `endsInHead` in `Rust/Syntax/Ready.lean`).

**Known elsewhere.** Not searched yet.
