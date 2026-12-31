# How `feImage` shows an element of the document

**Section.** Filter Effects Module Level 1 (Working Draft of December 18 2018) 9.15.

## What the text says

"If the `href` references a stand-alone image resource such as a JPEG, PNG or SVG file, then the image resource is rendered according to the behavior of the `image` element; otherwise, the referenced resource is rendered according to the behavior of the `use` element. In either case, the current user coordinate system depends on the value of attribute `primitiveUnits` on the `filter` element."

## The problem

Three things of a `use` are not said: where its `x` and `y` come from, what the element inherits from, and whether a `symbol` is shown. A `use` shows a `symbol`, and its content inherits from the `use`.

## A program

```html
<svg width="6" height="6">
  <g fill="blue"><defs><rect id="r" width="2" height="3"/></defs></g>
  <filter id="f" filterUnits="userSpaceOnUse" x="1" y="1" width="4" height="4"><feImage href="#r"/></filter>
  <rect x="1" y="1" width="3" height="3" filter="url(#f)"/>
</svg>
```

By the words the picture is black, for the `filter` has no `fill`, and it begins at (0, 0), so the filter region cuts it off at 1.

## What browsers do

Chromium 159 and WebKit 27.2 draw a blue rectangle of 2 by 3 at (1, 1): it begins at the corner of the primitive's subregion, and keeps the style that it has where it stands. Neither shows a `symbol`. Firefox 162 shows nothing for an element that isn't rendered itself, and its own picture for one that is. They differ further: WebKit leaves out the element's own `transform`, and with `primitiveUnits="objectBoundingBox"` both draw something else than a scaled element. All on Dec 31 2026 (`tests/operations/effects.js`, a filter by an element …, thirteen cases).

## What the transcription does

A copy of the element as a `use` has one, from the corner of the subregion and with the style of the element where it stands, without a `symbol`: `FeImage` in `spec-data/filter-effects/20181218/primitives.notation`.

## Known elsewhere

Not looked for.
