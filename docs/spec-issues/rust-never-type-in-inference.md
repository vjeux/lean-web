# The never type while types are found

**Clause**: the FLS of Dec 18 2026, types-and-traits.fls_hf0cfkrmt655 and types-and-traits.fls_l1G52a0qqEes; the Rust Reference 1.101.0, coerce.types.never and divergence.fallback.

**What the texts say.** The two don't agree, in two places.

* The FLS: “The never type is unifiable with any other type.” The Reference has it only as a coercion, “`!` to any `T`”, and a coercion happens at the places that it lists. So by the FLS a value of type `(u8, !)` is one of type `(u8, u8)`, and by the Reference it isn't.
* The FLS: “If there are any remaining diverging type variables that have not been unified with a concrete type, unify them with the unit type.” The Reference: “If a type to be inferred is only unified with diverging expressions, then that type will be inferred to be `!`.”

**What `rustc` 1.101.0 does.** As the Reference says, in both.

| Program | Answer |
|---|---|
| `fn f(x: !) -> u8 { x }` | taken |
| `fn f(x: (u8, !)) -> (u8, u8) { x }` | E0308 |
| `fn f(x: [!; 0]) -> [u8; 0] { x }` | E0308 |
| `trait T {} impl T for ! {} fn g<A: T>() -> A { loop {} } fn f(b: bool) { let x = if b { g() } else { return }; }` | taken |
| the same with `impl T for ()` | E0277: “the trait bound `!: T` is not satisfied” |

**What the transcription does.** What the Reference says, which holds where the two differ (spec 073 DEC-2): `unify` in `Rust/Types/Typ.lean` takes `!` for `!` alone, `coerce` in `Rust/Types/Coerce.lean` coerces it, and `settled` has `!` for what nothing else was found out of.

**Known elsewhere.** The second changed with the 2024 edition and then for all editions; the FLS has what was before. Not searched any further.
