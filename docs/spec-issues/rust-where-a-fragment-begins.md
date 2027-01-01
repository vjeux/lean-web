# Which tokens a fragment of a macro can begin with

**Clause**: the Rust Reference 1.101.0, macro.decl.transcription.lookahead and macro.decl.meta.specifier.

**What the text says.** “When matching, no lookahead is performed; if the compiler cannot unambiguously determine how to parse the macro invocation one token at a time, then it is an error.” So it decides at one token whether a metavariable goes on there, and with `($($a:ident)* $b:expr)` that decides whether an invocation is an error. Nothing says by which tokens: the forms of expressions, types and patterns that the grammar has are one answer, and it’s another one than `rustc` gives.

**What `rustc` 1.101.0 does.** Asked about each of 104 tokens with `macro_rules! m { ($(T)* $v:kind) => {} } m!{T}`, in all four editions: where the kind can begin with `T`, the invocation is ambiguous. A word below is an identifier or a keyword, but not `_`.

| Kind | Tokens |
|---|---|
| `ident` | any word |
| `lifetime` | a lifetime |
| `tt`, `item`, `stmt` | any token but one that closes a bracket |
| `block` | `{` |
| `literal` | a literal, `true`, `false`, `-` |
| `meta`, `path` | any word, `_`, `::` |
| `pat`, `pat_param` | any word, `_`, a literal, `(` `[` `::` `-` `&` `&&` `<<` `<` `..` `...`, and `\|` where it may have several alternatives: for `pat` from the 2021 edition on |
| `ty` | a word that is no keyword, `_`, a lifetime, `crate` `self` `super` `Self` `dyn` `extern` `fn` `for` `impl` `unsafe` `typeof`, and `(` `[` `::` `*` `!` `&` `&&` `<<` `<` `?` |
| `vis` | any word, `_`, a lifetime, and `,` `(` `[` `::` `*` `!` `&` `&&` `<<` `<` `?` |
| `expr`, `expr_2021` | a word that is no keyword, a literal, a lifetime, `crate` `self` `super` `Self` `async` `break` `continue` `false` `for` `if` `loop` `match` `move` `return` `static` `true` `unsafe` `while` `box` `yield` `try` `gen`, and `(` `[` `{` `::` `-` `*` `!` `&` `\|` `&&` `\|\|` `<<` `<` `..` `...` `..=` `#`; for `expr` from the 2024 edition on also `_` and `const` |

So every keyword begins a pattern and none of `;` and `,` begins an expression, `..=` begins an expression and no pattern, and `item` and `stmt` are tried on everything: `($($i:ident)* $s:stmt)` is ambiguous for any invocation that has an identifier in it. A keyword is one of the edition of its token: `dyn`, `async`, `await` and `try` are none in the 2015 edition.

**What the transcription does.** The table, as `Fragment.canBegin` in `Rust/Macro/Match.lean`.

**Known elsewhere.** Not searched yet.
