# Procedural macros: what comes back of them, what they get, and their functions

**Clause**: the Rust Reference 1.101.0, macro.proc.derive.output, macro.proc.token.conversion.to-proc_macro, macro.proc.proc_macro.allowed-positions, macro.proc.derive.allowed-positions and macro.proc.attribute.allowed-positions; the FLS of Dec 18 2026, macros.fls_my93neopj9x0, macros.fls_ofzql79i9if, macros.fls_mo00vqm9xfqc, macros.fls_y700oif45wum, macros.fls_j1wsyzip2qb3, macros.fls_gr9wugeqyb3b and macros.fls_hhsf1a9p6o55.

**What the texts say.**

* “The output `TokenStream` must be a (possibly empty) set of items”, of a derive macro, and the FLS: “It is a static error if the output `proc_macro::TokenStream` does not constitute zero or more items.”
* What another macro has matched “may be wrapped into delimited groups (`Group`) with implicit delimiters (`Delimiter::None`) when it's necessary for preserving parsing priorities”. Nothing says for which fragments that is, but that “`tt` and `ident` substitutions are never wrapped into such groups”.
* The function of each kind has a type and the Rust ABI, and “No other function qualifiers are allowed”, where that of a derive macro “may be `const`”. By the FLS each of them “shall lack function qualifiers” and “shall lack generic parameters”.

**What `rustc` 1.101.0 does.** In these programs `m` is a crate with macros: `m::Writes1` derives the token `1`, `m::same!` gives back what it gets, and `m::kinds!` says what it got.

| Program | Answer |
|---|---|
| `#[derive(m::Writes1)] struct S;` | taken, and nothing comes of the `1` |
| `m::same!(1);` in a module | refused: “macro expansion ignores `1` and any tokens following” |
| `macro_rules! n { ($x:literal) => { m::kinds!($x); }; } n!(1);` | the macro gets a group without delimiters, and so for every fragment but `ident` and `tt`, also for a lifetime |
| `#[proc_macro] pub const fn m(x: TokenStream) -> TokenStream { x }` | taken, and so for an attribute macro |
| `#[proc_macro] pub fn m<'a>(x: TokenStream) -> TokenStream { x }` | taken, for each of the three |
| the same with `<const N: u8>` or `<T>` | refused: “type annotations needed” |

**What the transcription does.** As `rustc`, but for lifetimes, which are tokens here and come without a group: `readDerived` in `Rust/Names/Load.lean` takes the items that stand in front of the first token with which none begins, `treesOfFragment` in `Rust/Macro/Tokens.lean` makes a group of every fragment, and `wrongProcedural` in `Rust/Values/Procedural.lean` lets `const` and lifetimes through.

**Known elsewhere.** Not searched.
