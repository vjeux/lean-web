# Which attributes a parameter can have

**Clause**: the Rust Reference 1.101.0, items.fn.param-attributes.intro beside comments.doc.attributes.

**What the text says.** “Outer attributes are allowed on function parameters and the permitted built-in attributes are restricted to `cfg`, `cfg_attr`, `allow`, `warn`, `deny`, and `forbid`.” Of documentation comments it says that “they are equivalent to writing `#[doc="..."]` around the body of the comment”.

**What `rustc` 1.101.0 does.**

| Program | Answer |
|---|---|
| `fn f(#[expect(unused)] a: u8) {}` | taken, though `expect` isn’t in the list |
| `fn f(#[doc = "a"] a: u8) {}` | taken, though `doc` isn’t in the list |
| `fn f(/** a */ a: u8) {}` | refused: “documentation comments cannot be applied to function parameters”. So the comment is not equivalent to the line above |
| `fn f(#[doc(hidden)] a: u8) {}`, `fn f(#[doc] a: u8) {}` | refused: `doc` can only have a string here |
| `fn f(#[rustfmt::skip] a: u8) {}` | taken |
| `fn f(#[inline] a: u8) {}`, `fn f(#[must_use] a: u8) {}` | refused, as the text says |
| `unsafe extern "C" { fn f(a: u8, #[inline] ...); }` | taken: of an attribute on `...` only the name is looked up, where the function has no body |
| `unsafe extern "C" { fn f(a: u8, #[nothing] ...); }` | refused |

**What the transcription does.** The same, for functions, closures, methods, types of function pointers and the functions of external blocks. What is refused breaks items.fn.param-attributes.intro (`isForParams` in `Rust/Names/Builtins.lean`; `Attribute.isComment` tells a comment from the attribute that it stands for).

**Known elsewhere.** Not searched yet.
