# SVG 2: which attributes of HTML's `script` the `script` of SVG has

**In:** [SVG 2, 15.9](https://svgwg.org/svg2-draft/interact.html#ScriptElement), "The 'script' element", and 15.10.1, "Interface SVGScriptElement".

## What the text says

“A ‘script’ element is equivalent to the ‘script’ element in HTML”, and its attributes are `type`, `href` and `crossorigin`. A note of the group from 2012 says that “SVG 2 will allow async/defer on ‘script’”, and neither its attributes nor its interface have them.

## What browsers do

Asked with `tests/operations/svgscripts.js` on Jan 1 2027:

- `integrity` counts in all three (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2): a file that isn't the one that it names doesn't run.
- `language`, `nomodule`, `event` with `for`, and `charset` don't: such a script runs in all three, where HTML's would not for the first three.
- `src` is no attribute of it: the text of the element runs.
- As members of the interface all three have `async` beside `type` and `href`. Firefox has `defer` and `fetchPriority`, and Firefox and WebKit have `referrerPolicy` and `crossOrigin`, which Chromium doesn't have.

Web-platform-tests asserts that `async` and `defer` have the effect that HTML gives them, and that there is a member `async` (`svg/interact/scripted/async-01.svg` to `async-04.html`, `defer-01.svg`). What browsers do with the two while they read a file was not measured here.

## What we do

The steps of HTML's `script` run for SVG's, and see only these of its attributes: `type`, `crossorigin`, `async`, `defer`, `integrity`, and `href` in the place of `src` (`AnAttributeOfAScript` in `spec-data/html/2026-07/script-elements.notation`). The interface is that of the text, without the member `async`.

## What we suggest

Name the attributes that the element shares with HTML's, and put `async` and `defer` into its table and its interface.
