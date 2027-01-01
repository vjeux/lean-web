# SVG 2: what a fragment identifier is when it has a space, a mistake, or something more

**In:** [SVG 2, 16.3.2](https://svgwg.org/svg2-draft/linking.html#SVGFragmentIdentifiersDefinitions), "SVG fragment identifiers definitions".

## What the text says

A fragment identifier is a name (an `XML_Name`), a view `svgView(…)` with `viewBox(…)`, `preserveAspectRatio(…)` and `transform(…)` between semicolons, a place `xywh=…`, or a time `t=…`. Behind a name or a view there can be times, and behind a time places. Of places and times it says that they are “as defined in [Media Fragments URI 1.0 (basic)]”.

Three things are left open or are said in two ways:

- “Spaces are allowed in fragment specifications.” The grammar has none, and web-platform-tests reads the opposite: a space is right between the numbers of `viewBox(…)`, and wrong beside the parentheses of `svgView( … )` and beside a semicolon (`svg/linking/reftests/svgview-spaces.html`, `svgview-spaces-around-semicolon.html`, `svgview-spaces-between-viewbox-parameters.html`).
- Nothing says what becomes of an identifier with a mistake in one of its parts.
- `zoomAndPan(…)` of SVG 1.1 isn't in the grammar any longer.

## What browsers do

With pages that show a drawing in an `image` (`tests/operations/views.js`; Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2, asked on Jan 1 2027), all three agree that

- percent signs are taken out first: `#%76` is the view `v`, and `%3B` separates as a semicolon does;
- every ID counts as a name, also `a b` and `xywh=2,0,3,1`, and before the place that it could be;
- one mistake makes the whole identifier void: an unknown attribute, two semicolons, a semicolon in front, three or five numbers, a negative width, an aspect ratio or a transform that is none;
- one semicolon may end the attributes of a view;
- `zoomAndPan(disable)` and `zoomAndPan(magnify)` are allowed and do nothing, and another word in them is a mistake.

Chromium allows spaces beside the parentheses of a view and beside its semicolons. Chromium and WebKit also allow two attributes of a kind, of which the last one counts, `viewTarget(…)`, and anything behind the closing parenthesis. Only Firefox has places and times, and it turns and scales `transform(…)` around the middle of the drawing. Those are rows of [docs/disagreements.md](../disagreements.md).

## What web-platform-tests adds

A place has four whole numbers without a sign or a space, the last two above 0, in `pixel:` or `percent:`, and in percent it ends within the drawing. What goes beyond the drawing otherwise is cut off, and a place that lies outside is no place. Of several the last one counts (`media-fragment-spatial-*.html` beside the tests above).

## What we do

As all three where they agree, and as web-platform-tests where they don't. Spaces are for what stands between the parentheses of one attribute. The steps are `TheFragmentIdentifierIn` and those behind it in `spec-data/svg2/20261006/linking.notation`.

## What we suggest

Write the spaces into the grammar, and say that an identifier that the grammar doesn't have selects nothing.
