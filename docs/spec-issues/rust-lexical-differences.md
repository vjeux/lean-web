# Where Rust's two texts differ about tokens

**Clause**: the FLS of Dec 18 2026, its chapter on lexical elements; the Rust Reference 1.101.0, comments, ident, lex.

**What the texts say.** Each place, and whom `rustc` 1.101.0 agrees with:

| What | The FLS | The Reference | `rustc` |
|---|---|---|---|
| `b'\xFF'`, `b"\xFF"` | `ByteEscape` has an octal digit first, so at most `\x7F` | two hexadecimal digits | taken |
| `c"\xC3"` | `AsciiEscape`, so at most `\x7F` | as in bytes | taken |
| `c"\0"` | `AsciiEscape` has `\0` | excluded (lex.token.str-c.null) | refused |
| A carriage return alone in a comment that is no documentation | “Character 0x0D (carriage return) shall not appear in a comment” (fls_6fxcs17n4kw) | only in doc comments (comments.doc.bare-crs) | taken |
| `gen` | no keyword | reserved since 2024 | refused as a name in 2024 |
| `"a"b`, `1b` as tokens that a macro gets | a literal has no suffix but for numbers, and these only the names of types | any suffix (lex.token.literal.suffix.validity) | taken |
| `r` with 256 `#` | any number of them | at most 255 | refused |
| `<-` | no punctuator | a token | `x<-1` is refused |
| `5f32` | a float literal | an integer literal with a suffix, which is a floating-point literal expression | the same value |
| U+200C and U+200D in an identifier | not allowed (fls_cs6cbw625np1) | not allowed (ident.zero-width-chars) | taken, with a warning |

Both texts say that identifiers are normalized to NFC, and `rustc` doesn’t do it with those in a format string: with `let é = 1;` it refuses `format!("{é}")` where the second `é` is written as `e` and U+0301.

Both texts say that identifiers are those of Unicode 17.0, and `rustc` keeps to that: it takes U+16EA0, which is new in 17.0, and refuses U+0558, which is new in 18.0. Its library has the data of 18.0 (`UNICODE_VERSION`).

**What the transcription does.** What the Reference says, in each of these but two, where it does as `rustc`: U+200C and U+200D are taken in names, in lifetimes and in raw names, though not as their first character, and a name in a format string that isn't in NFC is no variable's name.

**Known elsewhere.** Not searched yet.
