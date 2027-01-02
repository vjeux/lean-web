# The macros of the standard library under `no_implicit_prelude` in the 2015 edition

**Clause**: the Rust Reference 1.101.0, names.preludes.no_implicit_prelude.edition2018, names.preludes.no_implicit_prelude.implicitly-imported-macros.

**What the text says.** “In the 2015 edition, the `no_implicit_prelude` attribute does not affect the `macro_use` prelude, and all macros exported from the standard library are still included in the `macro_use` prelude.” Before that a note names 19 macros that are in scope in every edition despite the attribute, such as `assert!`, `panic!` and `line!`.

**What `rustc` 1.101.0 does.** It looks up two things apart: what comes in from `std` or `core` by itself, which the attribute takes away in every edition but for the 19, and what an `extern crate` of the program has imported with `macro_use`, which stays in the 2015 edition.

| Program, in the 2015 edition | Answer |
|---|---|
| `#![no_implicit_prelude] thread_local!{}`, and the same with `vec!`, `println!`, `matches!`, `try!`, `write!`, `todo!` | refused: “cannot find macro” |
| `#![no_implicit_prelude] fn f() { assert!(true) }`, and the same with `panic!`, `unreachable!` and `line!` | taken |
| `#![no_implicit_prelude] #[macro_use] extern crate std as s; thread_local!{}` | taken |
| `#![no_implicit_prelude] #[macro_use(vec)] extern crate std as s; thread_local!{}` | refused |
| `#![no_std] #![no_implicit_prelude] fn f() { debug_assert!(true) }` | refused, and taken without the second attribute |

**What the transcription does.** The same (`Crate.used?` in `Rust/Names/Resolve.lean`): a crate has the macros that it has imported and those that came by themselves in two lists.

**Known elsewhere.** Not searched yet.
