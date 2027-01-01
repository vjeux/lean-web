# Attributes of tools without a prelude, and under other names

**Clause**: the Rust Reference 1.101.0, attributes.tool.prelude, names.preludes.no_implicit_prelude.excluded-preludes and attributes.diagnostics.lint.tool.activation.

**What the text says.** “Tool attributes are not available if the `no_implicit_prelude` attribute is used.” Each tool “resides in its own module in the tool prelude”, so that any module of the same name would hide it. Whether a tool’s attribute can stand inside of what it is for is said nowhere, and neither is which tools may be named in front of a lint.

**What `rustc` 1.101.0 does.**

| Program | Answer |
|---|---|
| `#![no_implicit_prelude] #[rustfmt::skip] fn f() {}` | taken, against the text |
| `mod rustfmt {} #[rustfmt::skip] fn f() {}` | E0433: the module hides the tool |
| `use rustfmt as r;` | taken |
| `use rustfmt as r; #[r::skip] fn f() {}`, `use rustfmt; #[rustfmt::skip] fn f() {}` | refused: “cannot use a tool module through an import” |
| `#![rustfmt::skip]`, `mod m { #![rustfmt::skip] }` | refused: “custom inner attributes are unstable” |
| `#[unsafe(rustfmt::skip)] fn f() {}` | refused |
| `#[rustfmt::skip[a]] fn f() {}` | taken: only the attributes of the language need parentheses |
| `#[allow(rustdoc::x)] fn f() {}`, `#[allow(rustfmt::x)] fn f() {}` | taken: of a lint the first name has to be a tool’s, `rustdoc` or `rustc` |
| `#[allow(clippy::a::b)] fn f() {}` | taken: any number of names can stand behind it |
| `#[allow(unknown::x)] fn f() {}`, `#[allow(::clippy::x)] fn f() {}` | E0710 |

**What the transcription does.** The same (`leadsToTool`, `wrongTool` and `wrongLints?` in `Rust/Names/Builtins.lean`). A path that leads to no attribute breaks attributes.kind.

**Known elsewhere.** Not searched yet.
