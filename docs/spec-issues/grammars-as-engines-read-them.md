# Two grammars that all engines read otherwise

- **Standards**: CSS Shapes 1 §3.1 (Candidate Recommendation Draft of Jun 12 2025) and SVG 2 §9.3.2, `d`.
- **Places and what all three engines do instead**, each asked with the page `tests/profiles/css/declarations`:
  1. `<shape()> = shape( <'fill-rule'>? from <position> <shape-command># )` has no comma behind the first position. `shape(from 0 0 line to 1px 1px)` is invalid in all three, and `shape(from 0 0, line to 1px 1px)` is what they take.
  2. `d` has “none | <string>”. `d: 'M0 0'` is invalid in all three, and they take `d: path("M0 0")`, the function of CSS Shapes.
- **Here**: as the engines. Both grammars stand in the table `css-grammars` in the place of what the texts have (`INSTEAD` in `crates/notation/src/web/grammars.rs`), and a path's data is that of the function's string. The attribute `d` has the data alone, as the text says.
- **Profiles**: all.
- **Reported upstream**: no.
