# Shorthands whose text says something that no engine does

- **Standards**: CSS Flexible Box Layout 1 §7.1 (`flex-property`), CSS Basic User Interface 4 §3.1 (`outline`), CSS Animations 2 §3.9, CSS Animations 1 §3.10, CSS Transitions 2 §2.5, Scroll-driven Animations 1 §2.3.3, §3.4.3 and CSS Fonts 4 §2.1.1.
- **Places and what all three engines do instead**, each asked with the page `tests/profiles/css/shorthands`:
  1. `flex` without a basis sets it to `0`. It is `0%` in all three, and WPT asks for that (`css/css-flexbox/parsing/flex-shorthand.html`).
  2. `outline: auto` sets `outline-color` to `auto` as well. It stays `currentcolor` in all three, and none of them takes `auto` for a color, which WPT asks for (`css/css-ui/parsing/outline-color-computed.html`).
  3. `<single-animation>` ends with a timeline. `animation: a 1s scroll()` is invalid in all three, and `auto` is never one there.
  4. “The first value that can be parsed as a time is assigned to the duration.” With `animation: -1s a` or `transition: -1s` that time can't be a duration, and it is the delay in all three.
  5. `view-timeline` doesn't set `view-timeline-inset` by its words. It does in all three, by `--a x 1px`, and resets it. The newer draft says the same.
  6. `none` stands alone for `view-timeline-name` and `scroll-timeline-name`. All three take it as one name of a list: `none, --a`.
  7. A name of a font with several words can't have a CSS-wide keyword in it, for these are no `<custom-ident>`. `font: 1em initial a` is the font “initial a” in all three.
- **Here**: 1 stands in `TheValuesOfFlex`. 2 isn't done at all, and `outline-color: auto` is still taken. 3 to 7 are in the table `css-grammars` in the place of what the texts have (`INSTEAD` in `crates/notation/src/web/grammars.rs`).
- **Profiles**: all.
- **Reported upstream**: no.
