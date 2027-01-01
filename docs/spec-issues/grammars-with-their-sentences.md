# Grammars that a sentence beside them makes narrower

- **Standards**: CSS Sizing 3 §3.2 (`<box-size>`), CSS Transitions 1 §2.1 (`<single-transition-property>`), CSS Animations 1 §3 (`<keyframes-name>`), CSS Lists 3 §4 (`<counter-name>`), CSS Counter Styles 3 §3 (`<counter-style-name>`), CSS Shapes 1 §3.1 (`circle()`, `ellipse()`), CSS Masking 1, appendix A (`clip`), CSS Borders 4 §3.5 (`border-radius`) and SVG 2 §13.8 (`paint-order`).
- **Places**, each with the sentence that its grammar doesn't have:
  1. `<box-size>` has a `<length-percentage>`, and “Negative values are invalid.”
  2. `<single-transition-property>` and `<keyframes-name>` have a `<custom-ident>`, which “also excludes the keyword none”. A `<counter-name>` and a `<counter-style-name>` have no `none` either.
  3. `<circle()>` and `<ellipse()>` share `<radial-size>`, one or two radii. “Two `<length-percentage>` values are invalid” in a circle, and an ellipse needs both: `ellipse(1px)` is invalid in all three engines.
  4. `rect()` of `clip` has commas, and “User agents must support separation with commas, but may also support separation without commas (but not a combination)”. All three do.
  5. `border-radius` has `<length-percentage>{1,4}` on both sides of its solidus. A value has the two sides, and not eight radii in a row.
  6. `paint-order` has `normal | [ fill || stroke || markers ]`, and the order in which the three stand is what the value says. `||` gives them in the grammar's order.
- **Here**: the table `css-grammars` has these grammars with what their sentences say (`INSTEAD` in `crates/notation/src/web/grammars.rs`), so that one reading of a value is enough. Nothing is taken that the sentences forbid, and nothing refused that they allow.
- **Profiles**: all.
- **Tests**: the suite `css`, `declarations/…`.
- **Reported upstream**: no. The texts are right as they stand, and only their grammars alone aren't enough.
