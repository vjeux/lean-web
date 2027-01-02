# SVG 2: `display: none` of what is never rendered

**In:** [SVG 2](https://www.w3.org/TR/2026/CRD-SVG2-20261006/), §5.3.2 (`defs`), §5.4.2 (`symbol`), §5.7.1 (`title`, `desc`), §5.8 (`metadata`), §6.2 (`style`), §13.7.4 (`marker`), §14.1 (paint servers), §15.9 (`script`).

## What the text says

“the display value for the 'defs' element must always be set to none by the user agent style sheet, and this declaration must have importance over any other CSS rule or presentation attribute.” The same stands for `symbol`, `marker`, the paint servers, `title`, `desc`, `metadata`, `style` and `script`. The instance of a `symbol` that a `use` names directly “must always have a computed value of inline for the display property”.

The user agent's style sheet of §6.8 has no such declaration.

## What browsers do

`getComputedStyle` says `inline` for all of them in Chromium and WebKit, and in Firefox for all but `style` and `script`, where the sheet of HTML says `none`; with `style="display: inline !important"` it is `inline` in all three. Nothing that is in them is drawn, whatever `display` says (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2 (Playwright's build 2413); `tests/operations/styling.js`, asked on Jan 2 2027).

The instance of a `symbol` with `symbol { display: none !important }` isn't drawn in any of them.

## What we do

`display` computes to what the style says, and these elements aren't rendered for what they are (`IsANeverRenderedElement`). An instance of a `symbol` is drawn unless its `display` is `none`.

## What we suggest

Say that these elements are not rendered whatever their `display` is, as §5.3.2 says already, and leave the computed value alone.
