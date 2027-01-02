# Signs that stand for two

**Clause**: the Rust Reference 1.101.0, lex.token.punct, paths.type, type.pointer.reference, expr.closure, lex.token.literal.float; the FLS of Dec 18 2026, fls_vm86olkeecer and fls_5zxdgxy8tjrq.

**What the texts say.** In the Reference the lexer makes one token of `>>`, `&&`, `||`, `<<`, `>=`, `>>=` and `<-`, and of `0.1` a number. Its grammar asks for a `>` behind a list of generic arguments, for a `&` in front of a type, and for the index of a tuple behind a `.`. So by its words `Vec<Vec<u8>>`, `&&str` and `x.0.1` are no programs. Of borrow expressions alone it says that `&&` counts as two (expr.borrow.and-and-syntax). The FLS has it for four of them: “A flexible compound punctuator may be treated as a single compound punctuator or two adjacent simple punctuators”, which are `&&`, `||`, `<<` and `>>`. It says nothing about the other three signs and about the number.

**What `rustc` 1.101.0 does.** It takes each of these apart:

| Program | What is taken apart |
|---|---|
| `let x: Vec<Vec<u8>>= y;` | `>>=` into `>`, `>`, `=` |
| `let x: Vec<u8>= y;` | `>=` into `>`, `=` |
| `fn f(x: &&u8)` | `&&` |
| `x: <<X as T>::A as T>::A`, `Vec<<Vec<u8> as IntoIterator>::Item>` | `<<` |
| `\|x: u8\|\|y: u8\| x + y` | `\|\|` |
| `S<-1>`, where `S` has a number as its parameter | `<-` into `<`, `-` |
| `s.0.1` and `s.0. 1` | the number into `0`, `.`, `1` |
| `macro_rules! m { (<$t:ty>) => { type A = $t; } } m!(<Vec<i32>>);` | `>>`, of which the type has the first sign and the matcher the second |

It refuses `x<-1` as a comparison, which is none by the Reference, either, for `<-` is a token there.

**What the transcription does.** The lexer makes the tokens of the Reference. Where the grammar asks for `<` or `>` around generic arguments and parameters and around the type of a qualified path, for `&` in front of a type, and for `|` around the parameters of a closure, it takes the first sign of a longer punctuation too, and goes on with what is left of it (`broken` in `Rust/Syntax/Ready.lean`). A number with a point, and with nothing else, is two indices behind a `.`. That the signs of a program stay the same is part of `read_sound`.

**Known elsewhere.** Not searched yet.
