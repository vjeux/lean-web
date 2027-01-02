# Whitespace that can’t be replaced

**Clause**: the Rust Reference 1.101.0, lex.whitespace.replacement; the documentation of `core::line` and `core::column`.

**What the text says.** “A Rust program has identical meaning if each whitespace element is replaced with any other legal whitespace element, such as a single space character.” Two things in a program look at it all the same: a comment that begins with `//` goes on to the next line feed, and `line!()` and `column!()` expand to the line and the column “on which it was invoked”.

**What `rustc` 1.101.0 does.**

| Program | Answer |
|---|---|
| `fn f() {} // g`, a line feed, `fn g() {} fn h() { g() }` | taken |
| The same with a space in the line feed’s place | taken only because nothing asks for `g` any more: all that follows is the comment |
| `const A: u32 = line!();` | `1` |
| `const A: u32 =`, a line feed, `line!();` | `2` |

**What the transcription does.** The same: what stands between tokens is no token (`Rust.Lexer.tokenOf`), and each keeps its place, for who asks where it stands.

**Known elsewhere.** Not searched yet.
