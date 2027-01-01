# Modules that are called like a primitive type

**Clause**: the FLS of Dec 18 2026, fls_Mt6xKI08viYw; the Rust Reference 1.101.0, names.preludes.lang and names.scopes.prelude.shadow.

**What the texts say.** `core` has modules that are called `u8` and `f64`, and whoever imports one of them writes `f64::from_bits(1)` all the same. By the Reference the module shadows the name of the prelude, and nothing is called `from_bits` in it. By the FLS the type wins wherever the name of a module is one of a primitive type too, if the path is that of a type or has several names, so that nobody could reach what such a module has: `f64::consts::PI` would be looked for in the type.

**What `rustc` 1.101.0 does.** It takes the module where the path leads to something in it, and else the type.

| Program | Answer |
|---|---|
| `mod f64 { pub const X: u8 = 1; } fn f() -> u8 { f64::X }` | taken: the constant of the module |
| `mod f64 {} fn f() -> f64 { f64::from_bits(1) }` | taken: the function of the type, and the type behind `->` |
| `mod f64 { pub fn from_bits(x: u8) -> u8 { x } } fn f() -> u8 { f64::from_bits(1) }` | taken: the function of the module |
| `mod u8 {} trait T {} impl T for u8 {}` | taken: the type |
| `struct f64; fn f() -> f64 { f64::from_bits(1) }` | E0599: a struct hides the type |
| `mod a { pub mod u8 {} } fn f() -> bool { a::u8::MAX == 255 }` | E0425: only the first name of a path |
| `mod u8 {} struct S<u8>(u8); fn f(x: S<bool>) -> bool { x.0 }` | taken: the parameter |

**What the transcription does.** The same (`resolve?` in `Rust/Written/Scope.lean`).

**Known elsewhere.** Not searched yet.
