# Representations that can’t be combined, and those of enums without variants

**Clause**: the Rust Reference 1.101.0, layout.repr.rust.intro, layout.repr.primitive.constraint, layout.repr.c.constraint and layout.repr.alignment.constraint-exclusive.

**What the text says.** Of `repr(Rust)`: “Using this representation explicitly through a `repr` attribute is guaranteed to be the same as omitting the attribute entirely.” Of enums without variants only `C` and the primitive representations are errors. “Combining two primitive representations together is an error.” How often `packed` may be there is not said.

**What `rustc` 1.101.0 does.**

| Program | Answer |
|---|---|
| `#[repr(C, Rust)] struct S { a: u8 }`, `#[repr(Rust, u8)] enum E { A }` | E0566: `Rust` is not the same as nothing |
| `#[repr(Rust, packed)] struct S { a: u8 }`, `#[repr(Rust, Rust)] struct S { a: u8 }` | taken |
| `#[repr(Rust)] enum E {}`, `#[repr(align(8))] enum E {}`, `#[repr()] enum E {}` | E0084: an enum without variants can have no `repr` at all |
| `#[repr(u8, u16)] enum E { A, B }` | a lint that refuses by default, against the text. Without the lint the last one counts: a value takes two bytes, and with `repr(u16, u8)` one |
| `#[repr(u8, align(8))] enum E { A }` | taken. The text: “`align` and `packed` may only be applied to the `Rust` and `C` representations.” |
| `#[repr(align(8))] struct A(u8); #[repr(packed)] struct B(A);` | taken. The text: “a `packed` type cannot transitively contain another `align`ed type” |
| `#[repr(C, align(8))] struct A(u8); #[repr(C, packed)] struct B(A);` | a lint that refuses by default |
| `#[repr(packed(2), packed(4))] struct S { a: u8 }` | E0634 |
| `#[repr(packed, packed(1))] struct S { a: u8 }` | taken: both say the same |
| `#[repr(transparent)] union U { a: u8 }` | E0658: a feature that isn’t stable, and by the text not allowed |

**What the transcription does.** The same (`wrongRepr?` in `Rust/Names/Builtins.lean`, `wrongByAttributes` in `Rust/Written/Forms.lean`). What only a lint refuses is taken, so `repr(u8, u16)` is, too, and the last one will have to count once layouts are written.

**Known elsewhere.** Not searched yet.
