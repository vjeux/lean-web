# What has to be right in what isn't compiled

**Clause**: the Rust Reference 1.101.0, cfg.attr.effect, macro.decl.syntax, expr.attr.never-before, patterns.syntax, and the rules for what an edition doesn't have yet.

**What the text says.** “If any predicate is false, the form is removed from the source code.” It doesn't say what has to hold of such a form first. It has to be read to know where it ends, so that its syntax counts. But which rules are syntax and which come behind it, the text only says in a few places, and for a macro that drops what it has matched there is the same question.

**What `rustc` 1.101.0 does.** These are taken, though the same is refused where it's compiled:

| Program | Answer |
|---|---|
| `#[cfg(windows)] macro_rules! m { $ }`, `#[cfg(windows)] macro_rules! m { ($x:nothing) => {} }` | taken: of a definition only the brackets have to match |
| `#[cfg(windows)] fn f() { let x = #[allow(unused)] a + b; }`, `#[cfg(windows)] fn f() { g(#[allow(unused)] 1..); }` | taken |
| `#[cfg(windows)] fn f(x: u8) { match x { 1...2 => {} _ => {} } }` | taken in every edition, as a footnote says, by which it's “semantically invalid” since 2021 |
| `#[cfg(windows)] fn f();`, `#[cfg(windows)] union U {}`, `#[cfg(windows)] enum E { pub A }` | taken |
| `#[cfg(windows)] #[inline(x(y))] fn f() {}`, `#[cfg(windows)] #[repr(nothing)] struct S;` | taken |

And these are refused:

| Program | Answer |
|---|---|
| `#[cfg(windows)] fn f() { g(#[allow(unused)] ..); }` | refused: attributes in front of a range without its first bound |
| `#[cfg(windows)] fn f() { a..b = 1..2; }` | refused |
| `#[cfg(windows)] fn f<'a>(x: &('a)) {}`, and `$x:ty` on `'a` in a macro | refused: a lifetime alone is no type. With a `+` behind it, it’s read as one |
| `#[cfg(windows)] #[allow(unused(x))] fn f() {}`, `#[cfg(windows)] #[allow(nothing::x)] fn f() {}` | refused: the attributes for lints are looked at first. But in what a macro has written they aren't, and what is no list of meta items is taken, such as `#[cfg(windows)] #[allow(unused dead_code)] fn f() {}` |

What an edition doesn't have is refused everywhere, also if a macro only matches it:

| Program | Edition | Answer |
|---|---|---|
| `#[cfg(windows)] async fn f() {}`, `macro_rules! m { ($i:item) => {} } m!(async fn g() {});` | 2015 | refused |
| `#[cfg(windows)] fn f() { if let 1 = 1 && true {} }`, `macro_rules! m { ($e:expr) => {} } m!(if let 1 = 1 && true {});` | 2021 | refused |
| `#[cfg(windows)] trait T { fn f((a, b): (u8, u8)) {} }` | 2015 | refused |

Last there are forms that no production of the text has. `rustc` takes them where they aren't compiled, also where a macro has matched them and drops them. Where they are compiled it refuses them, most since they belong to features that aren't stable, and the others by other rules:

| Program | Answer |
|---|---|
| `#[cfg(windows)] auto trait T {}`, `#[cfg(windows)] trait A = B;`, `#[cfg(windows)] macro m($a:expr) { $a }` | taken |
| `#[cfg(windows)] unsafe extern "C" { type A; }`, also with bounds | taken |
| `#[cfg(windows)] impl T for S { default fn f() {} }`, and `default` in front of a function, a constant, a type or `impl T for S`, in a trait, in an external block or free | taken |
| `#[cfg(windows)] default struct S;`, `#[cfg(windows)] default pub fn f() {}`, `#[cfg(windows)] default impl S {}` | refused |
| `fn f() { #[cfg(windows)] default fn g() {} }` | refused: in a body `default` is a name. Behind `pub`, and as an item that a macro has matched, it's taken |
| `#[cfg(windows)] fn f() { let x = try { 1 }; }` from the 2018 edition on, where `try` is a keyword | taken |
| `#[cfg(windows)] fn f(x: &dyn 'static) {}`, `#[cfg(windows)] fn f(x: &impl use<>) {}` | taken: any bound is read where one stands |
| `#[cfg(windows)] use Self as T;`, `#[cfg(windows)] #[Self::a] fn f() {}`, `#[cfg(windows)] Self!();` | taken: `Self` is read wherever a `SimplePath` stands |
| `#[cfg(windows)] const trait T {}`, `gen { 1 }`, `do yeet 1`, `become f()` and others | refused: their features are asked for where they are read |

**What the transcription does.** The same. The grammar reads these forms (`unstableRule` in `Rust/Syntax/Library.lean`), and where they are compiled they break the production that lacks them: items.syntax, items.traits.syntax, items.impl.syntax, items.associated.syntax, items.extern.syntax, expr.syntax, paths.simple.syntax, or the rules on the bounds of a type. What else is wrong as soon as it's read is in `wrongAsRead?` (`Rust/Syntax/Check.lean`) and `wrongLintsAsRead?` (`Rust/Names/Builtins.lean`), the grammar of each edition in `ruleOf` (`Rust/Syntax/Words.lean`), and all else is asked when something is compiled.

**Known elsewhere.** Not searched yet.
