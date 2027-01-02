# The first alternative that matches, where a later one goes on

**Clause**: the Rust Reference 1.101.0, notation.grammar.cut, and the productions `Statements`, `Visibility`, `MetaItem`, `FunctionParametersMaybeNamedVariadic` and `DualDirSpecExpression`.

**What the text says.** “The grammar uses ordered alternation: the parser tries alternatives left to right and takes the first that matches. If an alternative fails partway through a sequence, the parser normally backtracks and tries the next alternative.” In these five productions an alternative is the beginning of a later one, `` `pub` | `pub` `(` `crate` `)` `` and `Statement+ | Statement+ ExpressionWithoutBlock`. Who takes the first that matches never comes to the later one, and then a block with a value behind its statements is no block.

**What `rustc` 1.101.0 does.** It takes these, and each needs a later alternative:

| Production | Program |
|---|---|
| `Statements` | `fn f() -> u8 { f(); 1 }` |
| `Visibility` | `mod a { pub(crate) fn f() {} }` |
| `MetaItem` | `#[deprecated(since = "1", note = "a")] fn f() {}` |
| `FunctionParametersMaybeNamedVariadic` | `fn f(x: unsafe extern "C" fn(u8, ...)) {}` |
| `DualDirSpecExpression` | `asm!("", inout("rax") 1u64 => x)` |

**What the transcription does.** Over tokens (`Rust/Syntax/Parse.lean`) a later alternative is tried, too, when what stands behind the first one doesn’t match. Of two that end at the same place the first counts, so the order still says which of them it is. Over characters (`Rust/Grammar/Run.lean`) the sentence holds as it stands, and by it a file is divided into tokens. Some productions of the lexer are only asked whether a token that is there already is one of them, and then an alternative has to match all of it (`Rust.Lexer.isWhole`): `TUPLE_INDEX` has `DEC_LITERAL` in front of `BIN_LITERAL`, and `0b10` is one.

**Known elsewhere.** Not searched yet.
