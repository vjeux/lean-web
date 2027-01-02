# The boxes of web-platform-tests' pages for CSS 2

The suite `layout` opens the pages that [web-platform-tests](https://github.com/web-platform-tests/wpt) has in `css/CSS2/` for floats, clearance, normal flow, margins, paddings and `display`, and holds the boxes of their elements against what Chromium, Firefox and WebKit show. The pages are in the input `wpt-css`, at the commit that `external.toml` has; here are the answers, a file for each folder, in the form of `crates/operations-tests/src/answers.rs`.

Most of these pages are for a person who looks at them, or for a comparison of two pictures. So each is asked without its texts, its comments and its scripts, and with a script at its end that prints `x y width height` for each of its elements (`crates/operations-tests/src/layout.rs`). What is asked there is the layout of boxes alone: a page whose test is about its text asks less here than it does in WPT, and WPT's own way to judge it, by a picture or by a script, comes with what paints.

A case is right when it shows what one of the three browsers does, and counts as skipped when it needs something that has no steps yet, such as lines of text.

One page is as no browser shows it, `floats/floats-saturated-position-crash.html`, which asks only that nobody crashes. Its margins are ten times as large as the browser's largest lengths, and each browser has another largest one; ours is Chromium's. And a float in it stands behind a margin below 0: Chromium and WebKit put it above the top of its containing block, which rule 4 of CSS 2 §9.5.1 forbids, and Firefox and we don't (`docs/disagreements.md`).

The answers are made anew with:

```text
cargo run --release -p operations-tests -- ask-layout external/wpt-css/<version> chromium=<directory> firefox=<directory> webkit=<directory>
```
