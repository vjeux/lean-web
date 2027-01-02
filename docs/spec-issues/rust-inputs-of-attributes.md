# What may stand behind the name of an attribute

**Clause**: the Rust Reference 1.101.0, attributes.meta.literal-expr, attributes.meta.syntax, and the rules for the syntax of `ignore`, `inline`, `macro_export`, `test`, `used` and `link_ordinal`.

**What the text says.** Each attribute has a rule for its syntax. “Expressions in meta items must macro-expand to literal expressions, which must not include integer or float type suffixes.” That would let a macro stand in the place of every string behind `=`. Of `link_ordinal` there is no syntax.

**What `rustc` 1.101.0 does.** It takes more than these rules:

| Program | Answer |
|---|---|
| `#[inline = "x"] fn f() {}`, `#[ignore = 1] fn f() {}`, `#[test(x)] fn f() {}`, `#[macro_export(x)] macro_rules! m { () => {} }` | a lint that refuses by default |
| `#[used = "x"] static C: u8 = 1;` | taken |
| `#[inline(always,)] fn f() {}`, `#[cfg(unix,)] fn f() {}`, `#[optimize(size,)] fn f() {}` | taken: one comma may stand behind the last thing of any list, which these productions don’t have |
| `#[target_feature()] fn f() {}`, `#[deprecated()] fn f() {}` | taken |

And less:

| Program | Answer |
|---|---|
| `#[doc = concat!("a", "b")] fn f() {}`, `#[unsafe(export_name = concat!("a", "b"))] fn f() {}` | taken, as the text says |
| `#[path = concat!("a", "b")] mod m {}`, `#![recursion_limit = concat!("12", "8")]`, `#![type_length_limit = concat!("12", "8")]` | refused: “attribute value must be a literal”, or “malformed”. `crate_name` has to be a literal, too |
| `#[unsafe(export_name = "")] fn f() {}`, `#[unsafe(link_section = "a\0b")] fn f() {}` | refused. Only of `link_name` the text says which names are invalid |

`link_ordinal` has one number below 65536, and stands there once. In an external block without `link` it is taken, which the text leaves to “the `raw-dylib` linking kind”:

| Program | Answer |
|---|---|
| `unsafe extern "C" { #[link_ordinal(1)] fn f(); }` | taken |
| `#[link(name = "c")] unsafe extern "C" { #[link_ordinal(1)] fn f(); }` | refused, as the text says |
| `unsafe extern "C" { #[link_ordinal(70000)] fn f(); }`, `unsafe extern "C" { #[link_ordinal(1)] #[link_ordinal(2)] fn f(); }` | refused |

Of several `macro_use` on a module only the first is asked whether it has a list, which the text allows on `extern crate` alone:

| Program | Answer |
|---|---|
| `#[macro_use] #[macro_use(m)] mod a {}` | taken |
| `#[macro_use(m)] #[macro_use] mod a {}` | refused: “arguments to `macro_use` are not allowed here” |

`deprecated` has no rule for how often it may be there, as nearly all others do:

| Program | Answer |
|---|---|
| `#[deprecated] #[deprecated] fn f() {}` | refused: “multiple `deprecated` attributes” |

**What the transcription does.** The same, and what only a lint refuses is taken (the table `builtins`, `Form.holds` and `wrongValue?` in `Rust/Names/Builtins.lean`, `Attribute.withoutComma` in `Rust/Names/Attribute.lean`).

**Known elsewhere.** Not searched yet.
