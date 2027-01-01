# Giving on what not everybody may use

**Clause**: the Rust Reference 1.101.0, vis.reexports and items.use.visibility.

**What the text says.** “A public `use` declaration can therefore redirect some public name to a different target definition: even a definition with a private canonical path, inside a different module.” And: “When re-exporting a private item, it can be thought of as allowing the ‘privacy chain’ being short-circuited through the reexport instead of passing through the namespace hierarchy as it normally would.” It doesn’t say that the item itself has to be public, and by these words `pub use` would be a way to make a private item public.

**What `rustc` 1.101.0 does.** An import can’t let more modules use something than may use it already.

| Program | Answer |
|---|---|
| `mod a { mod b { pub fn f() {} } pub use self::b::f; } use a::f;` | taken: `f` is public, and only its module is private |
| `mod a { fn f() {} pub mod b { pub use super::f; } }` | E0364: “`f` is private, and cannot be re-exported” |
| `mod a { pub(crate) fn f() {} } pub use a::f;` | E0364: “only public within the crate” |
| `mod a { pub mod b { pub(super) fn f() {} } pub use b::*; }` | taken: who imports `f` from `a` gets it with the visibility that it has |
| `mod a { pub mod b { pub(super) fn f() {} pub struct f { x: u8 } } pub use b::f; }` | taken, and only the struct is given on |
| `mod a { pub struct S(pub(crate) u8); } pub use a::S;` | taken: the struct is public, and its constructor stays one of the crate |
| `mod a { pub(crate) fn g() {} pub(crate) mod g {} } pub use a::g;` | E0364: nothing that is called so is visible enough |
| `macro_rules! m { () => {} } pub use m;` | E0364: without `macro_export` a macro is for its crate |
| `extern crate core as c; pub mod a { pub use c; }` | a lint that refuses by default, E0365 |

**What the transcription does.** The same (`World.taken?` and `World.takenByGlob?` in `Rust/Names/World.lean`, `World.givenOn` in `Rust/Names/Resolve.lean`), and it refuses by the name vis.reexports.private-item. What only a lint refuses is taken.

**Known elsewhere.** Not searched yet.
