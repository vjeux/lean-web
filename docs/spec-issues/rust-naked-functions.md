# What is in the body of a naked function

**Clause**: the Rust Reference 1.101.0, attributes.codegen.naked.body.

**What the text says.** “The function body must consist of exactly one `naked_asm!` macro invocation.” Whether a block around the invocation, an empty statement or an item beside it is allowed is not said, and nothing is said of the parameters.

**What `rustc` 1.101.0 does.**

| Program | Answer |
|---|---|
| `#[unsafe(naked)] extern "C" fn f() { core::arch::naked_asm!("ret"); }` | taken |
| `#[unsafe(naked)] extern "C" fn f() { { core::arch::naked_asm!("ret") } }`, `#[unsafe(naked)] extern "C" fn f() { {} core::arch::naked_asm!("ret") }`, `#[unsafe(naked)] extern "C" fn f() { ; core::arch::naked_asm!("ret") }` | taken: blocks and empty statements count for nothing |
| `#[unsafe(naked)] extern "C" fn f() { const C: u8 = 1; core::arch::naked_asm!("ret") }` | taken: an item isn’t executed |
| `#[unsafe(naked)] extern "C" fn f() { (); core::arch::naked_asm!("ret") }`, `#[unsafe(naked)] extern "C" fn f() { return core::arch::naked_asm!("ret") }`, `#[unsafe(naked)] extern "C" fn f() { }` | E0787: “naked functions must contain a single `naked_asm!` invocation” |
| `#[unsafe(naked)] #[ignore] extern "C" fn f() { core::arch::naked_asm!("ret") }`, `#[unsafe(naked)] #[should_panic] extern "C" fn f() { core::arch::naked_asm!("ret") }` | taken. The text: “The testing attributes cannot be applied to a naked function.” Of these `rustc` refuses `test` alone, and only when tests are compiled |
| `#[unsafe(naked)] extern "C" fn f(a: u8, _: u8) { core::arch::naked_asm!("ret") }` | taken |
| `#[unsafe(naked)] extern "C" fn f(mut a: u8) { core::arch::naked_asm!("ret") }`, `#[unsafe(naked)] extern "C" fn f((a, b): (u8, u8)) { core::arch::naked_asm!("ret") }` | refused: “patterns not allowed in naked function parameters” |

**What the transcription does.** The same, by the name attributes.codegen.naked.body (`nakedIn` and `checkNaked` in `Rust/Written/Items.lean`).

**Known elsewhere.** Not searched yet.
