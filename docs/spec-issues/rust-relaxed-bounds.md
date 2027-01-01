# Where `?Sized` can stand, and how often

**Clause**: the Rust Reference 1.101.0, bound.sized beside type.impl-trait.bounds.

**What the text says.** “`?` is only used to relax the implicit `Sized` trait bound for type parameters or associated types. `?Sized` may not be used as a bound for other types.” How many of them there can be it says of one place only, of `impl Trait`: “no more than one opt-out bound”. And nothing says whether a parameter can be relaxed by an item that doesn’t declare it.

**What `rustc` 1.101.0 does.**

| Program | Answer |
|---|---|
| `fn f<T>(x: &T) where T: ?Sized {}`, `trait T { type A: ?Sized; }` | taken |
| `fn f<T: ?Sized + ?Sized>(x: &T) {}` | E0203: “duplicate relaxed `Sized` bounds” |
| `trait A<T: ?Sized> { fn f() where T: ?Sized; }` | refused: “this relaxed bound is not permitted here”, for `T` is a parameter of the trait |
| `fn f<T>(x: &T) where Vec<T>: ?Sized {}`, `trait T: ?Sized {}`, `fn f<T: ?Copy>(x: T) {}` | refused, as the text says |

**What the transcription does.** The same, and it refuses by the name bound.sized (`wrongBounds?` in `Rust/Written/Bounds.lean`).

**Known elsewhere.** Not searched yet.
