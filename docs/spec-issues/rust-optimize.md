# The attribute `optimize`, which neither text has

**Clause**: the Rust Reference 1.101.0, attributes.builtin; the FLS of Dec 18 2026, its chapter on attributes.

**What the text says.** “The following is an index of all built-in attributes.” `optimize` is not in it, and the FLS has none of that name either. Only [RFC 2412](https://rust-lang.github.io/rfcs/2412-optimize-attr.html) describes it, as a feature that is not stable: “The `#[optimize]` attributes are just a hint to the compiler and are not guaranteed to result in any different code.”

**What `rustc` 1.101.0 does.** It takes `#[optimize]` without any feature:

| Program | Answer |
|---|---|
| `#[optimize(size)] fn f() {}`, `#[optimize(speed)] fn f() {}`, `#[optimize(none)] fn f() {}` | taken. The RFC doesn’t have `none` |
| `#[optimize] fn f() {}`, `#[optimize(other)] fn f() {}`, `#[optimize = "size"] fn f() {}` | refused |
| `#[optimize(size)] struct S;`, `#[optimize(size)] mod m {}`, `trait T { #[optimize(size)] fn f(); }` | refused. By the RFC a module could have it, and on a struct there would be a lint |
| `#[optimize(size)] #[optimize(size)] fn f() {}` | refused |
| `#[optimize(none)] #[inline] fn f() {}` | refused: “`#[optimize(none)]` cannot be used with `#[inline]` attributes” |
| `#[optimize(none)] #[inline(never)] fn f() {}`, `#[optimize(size)] #[inline] fn f() {}` | taken |
| `#[unsafe(naked)] #[optimize(none)] extern "C" fn f() { core::arch::naked_asm!("ret") }` | E0736 |

**What the transcription does.** The same, and otherwise nothing: a hint changes no behavior. As there is no rule to name, what is refused breaks attributes.builtin (`builtins` in `Rust/Names/Builtins.lean`, `wrongByAttributes` in `Rust/Written/Forms.lean`).

**Known elsewhere.** Not searched yet.
