# Where an attribute may stand

**Clause**: the Rust Reference 1.101.0, the rules `allowed-positions` of its attributes.

**What the text says.** Nearly every attribute “may only be applied to” some forms. Behind most of these rules comes a note: “`rustc` ignores use in other positions but lints against it. This may become an error in the future.” Behind others there is none, and nothing says which of the two holds for a position that no rule names, such as a field, an arm of a `match` or an invocation of a macro.

**What `rustc` 1.101.0 does.** We asked it about 46 attributes of the language in 66 positions each. Four things differ from the text:

*It refuses some positions in spite of the note.*

| Program | Answer |
|---|---|
| `#[inline] struct S;`, `#[inline] mod m {}` | refused, with such a note |
| `struct S { #[inline] a: u8 }`, `fn f() { match 1 { #[inline] _ => {} } }`, `trait T { #[inline] fn f(); }` | taken: for fields, arms and functions without a body the note is right |
| `#[no_link] struct S;`, `#[automatically_derived] mod m {}` | the first is refused, the second taken, and both rules have the note |

*It takes some positions without a note.*

| Program | Answer |
|---|---|
| `#[no_std] fn f() {}`, `#[no_builtins] struct S;`, `#[windows_subsystem = "console"] fn f() {}` | taken: nothing but the crate root should have them |
| `struct S { #[track_caller] a: u8 }`, `#[track_caller] macro_rules! m { () => {} }` | taken |
| `struct S { #[non_exhaustive] a: u8 }` | taken |

*It takes two things that the text forbids.*

| Program | Answer |
|---|---|
| `#[must_use] #[must_use] pub fn f() -> u8 { 1 }` | taken. The text: “The `must_use` attribute may be used only once on an item.” |
| `#[target_feature(enable = "sse")] #[inline(always)] fn f() {}` | taken. The text: “The `#[inline(always)]` attribute may not be used with a `target_feature` attribute.” |

*It only has a lint for two things that the text forbids.*

| Program | Answer |
|---|---|
| `trait T { fn f(); } impl T for u8 { #[deprecated] fn f() {} }` | a lint that refuses by default. The text: “It cannot be applied to trait implementation items.” |
| `#[unsafe(no_mangle)] pub fn f<T>() {}` | a lint that refuses by default. The text: “The `no_mangle` attribute may not be used on an item with generic parameters.” |

Of `test` the text says that its functions are “monomorphic, that take no arguments, and where the return type implements the `Termination` trait”. That is only asked when tests are compiled:

| Program | Answer |
|---|---|
| `#[test] fn f<T>() {}`, `#[test] fn f(a: u8) {}` | taken. With `--test` both are refused |

Nearly all of them are taken on the invocation of a macro, and only the lint attributes, `doc`, `cfg`, `cfg_attr` and those of tools on a parameter ([rust-attributes-of-parameters](rust-attributes-of-parameters.md)).

**What the transcription does.** The same: each attribute has in one table the positions in which `rustc` takes it, and the rule that the others break (`builtins` in `Rust/Names/Builtins.lean`). What only a lint refuses is taken, as everywhere, so that in the last two tables the text isn’t followed.

**Known elsewhere.** Not searched yet.
