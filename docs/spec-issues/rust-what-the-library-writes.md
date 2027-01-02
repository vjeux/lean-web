# What a macro of the library may write into a program

**Clause**: the Rust Reference 1.101.0, expr.attr.restriction, attributes.kind and names.resolution.expansion.unresolved-invocations.

**What the text says.** “Outer attributes before an expression are allowed only in a few specific cases”, and a program has the attributes that the text lists. Nothing is said of what a macro of the standard library writes, which comes out of an invocation in a program like everything else.

**What `rustc` 1.101.0 does.** `matches!(x, 1)` writes `#[allow(…)] match x { … }` in the place of an expression, and `thread_local!` writes the attribute `#[thread_local]`, which isn’t stable. Both are taken, for the library may use its own features in what it writes, and a program that writes the same by itself is refused:

| Program | Answer |
|---|---|
| `fn f() { let b = matches!(1, 1); }` | taken |
| `fn f() { let b = #[allow(unused)] match 1 { _ => 1 }; }` | E0658 |
| `thread_local!(static A: u32 = 1);` | taken |
| `#[thread_local] static A: u8 = 1;` | E0658 |

**What the transcription does.** The same: every word has who wrote it, and what a macro of the library has written is held to what the library may have (`World.isOfLibrary` in `Rust/Names/Resolve.lean`).

**Known elsewhere.** Not searched yet.
