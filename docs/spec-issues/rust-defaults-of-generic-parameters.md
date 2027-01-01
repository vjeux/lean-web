# Where a generic parameter can have a default

**Clause**: the Rust Reference 1.101.0, the grammar of `TypeParam` and `ConstParam`, names.scopes.generic-parameters.order-independent and names.scopes.self.def-scope; the FLS of Dec 18 2026, fls_dy4gyepebe7b.

**What the texts say.** The grammar lets every type parameter and every constant parameter have a default. No rule says on which items that is so, nor that one with a default has to stand behind those without. “All parameters are in scope within the generic parameter list regardless of the order they are declared”, and `Self` of a struct is in scope in its generic parameters.

**What `rustc` 1.101.0 does.**

| Program | Answer |
|---|---|
| `struct S<T = u8>(T);`, `trait T<U = Self> {}`, `type A<T = u8> = Vec<T>;`, and on an enum or a union | taken |
| `fn f<T = u8>(x: T) {}`, `impl<T = u8> S<T> {}` | a lint that refuses by default: “defaults for generic parameters are not allowed here” |
| `fn f<const N: usize = 1>() {}`, `impl<const N: usize = 1> S<N> {}`, `trait T { type A<U = u8>; }` | refused, with the same words |
| `struct S<T = u8, U>(T, U);` | refused: “generic parameters with a default must be trailing” |
| `struct S<T, U = T>(T, U);`, `struct S<const M: usize, const N: usize = M>([u8; M], [u8; N]);` | taken |
| `struct S<T = U, U = u8>(T, U);` | E0128: a default “cannot reference parameters before they are declared” |
| `struct S<T = Self>(T);` | E0735: “generic parameters cannot use `Self` in their defaults” |

**What the transcription does.** The same, and what only a lint refuses is taken. It refuses by the name items.generics.syntax (`wrongGenerics` in `Rust/Written/Forms.lean`, `Env.defaultOf` in `Rust/Written/Scope.lean`).

**Known elsewhere.** Not searched yet.
