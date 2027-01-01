# Attributes of the language under another name

**Clause**: the Rust Reference 1.101.0, names.resolution.expansion.macros.ambiguity.built-in-attr.

**What the text says.** “User-defined attributes or derive macros may not shadow built-in non-macro attributes (e.g. inline).” Its example imports one, `use inline as helper`, and has an error only for the ambiguity with the helper attribute of a derive macro. Whether `#[helper]` would be `#[inline]` without that macro is not said.

**What `rustc` 1.101.0 does.**

| Program | Answer |
|---|---|
| `use inline as i;` | taken: the import itself finds something |
| `use inline as i; #[i] fn f() {}` | refused: “cannot use a built-in attribute through an import” |
| `use core::prelude::v1::test as t; #[t] fn f() {}`, `use test as t; #[t] fn f() {}` | taken: `derive`, `test` and `global_allocator` are macros of the library, which can have any name |
| `use core::prelude::v1::derive as test; #[test(Clone)] struct S;` | taken, and `S` is `Clone`: an import comes before the prelude |
| `use core::prelude::v1::test as inline; #[inline] fn f() {}` | E0659: “`inline` is ambiguous” |
| `macro_rules! inline { () => {} } #[inline] fn f() {}` | taken: this macro is no attribute |

**What the transcription does.** The same. `derive`, `test` and `global_allocator` are looked up as macros are, one after the other, and all other attributes by their names alone (`Attribute.isOpen` in `Rust/Names/Expand.lean`, `goOnWith` in `Rust/Names/Load.lean`, `isShadowed` in `Rust/Names/Builtins.lean`).

**Known elsewhere.** Not searched yet.
