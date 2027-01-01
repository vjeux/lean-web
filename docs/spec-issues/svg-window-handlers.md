# SVG 2: an `svg` has the event handlers of a window

**In:** [SVG 2, 5.13.2](https://svgwg.org/svg2-draft/struct.html#InterfaceSVGSVGElement), "Interface SVGSVGElement".

## What the text says

“SVGSVGElement includes WindowEventHandlers;”. So `onhashchange`, `onbeforeunload`, `onstorage` and 13 others are members of every `svg`, as they are of `body` and `frameset` in HTML.

## What browsers do

None of the 16 is a member in any of the three (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2; `tests/operations/svgscripts.js`, the handlers of a window on an svg, asked on Jan 1 2027).

Web-platform-tests asserts the line of the IDL (`svg/idlharness.window.js`).

## What we do

As the text says.

## What we suggest

Take the line out: a drawing in a page would otherwise set the handlers of the window that it is in.
