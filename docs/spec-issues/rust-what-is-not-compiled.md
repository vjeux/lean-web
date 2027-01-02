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

Last there are forms that no production of the text has. `rustc` takes them where they aren't compiled, and refuses them elsewhere, three since they belong to features that aren't stable and two by other rules:

| Program | Answer |
|---|---|
| `#[cfg(windows)] auto trait T {}`, `#[cfg(windows)] unsafe extern "C" { type A; }`, `#[cfg(windows)] impl T for S { default fn f() {} }` | taken |
| `#[cfg(windows)] fn f(x: &dyn 'static) {}`, `#[cfg(windows)] use Self as T;` | taken |

**What the transcription does.** The same, but for the last ones, which are refused, since no production has them. What is wrong as soon as it's read is in `wrongAsRead?` (`Rust/Syntax/Check.lean`) and `wrongLintsAsRead?` (`Rust/Names/Builtins.lean`), the grammar of each edition in `ruleOf` (`Rust/Syntax/Words.lean`), and all else is asked when something is compiled.

**Known elsewhere.** Not searched yet.
