# A `use` of a group in a `clipPath`

**Section.** CSS Masking Module Level 1 (Candidate Recommendation Draft of August 5 2021) 6.1.

## What the text says

"If a `use` element is a child of a `clipPath` element, it must directly reference `path`, `text` or basic shapes elements. Indirect references are an error and the `clipPath` element must be ignored." So an element whose `clipPath` has a `use` of a `g` isn't clipped.

## The problem

No engine ignores the `clipPath`.

## A program

```html
<svg width="6" height="6">
  <defs><g id="g"><rect width="3" height="6"/></g></defs>
  <clipPath id="c"><use href="#g"/></clipPath>
  <rect width="6" height="6" fill="red" clip-path="url(#c)"/>
</svg>
```

By the text a red square of 6 by 6. In the browsers nothing.

## What browsers do

With this one child the three draw nothing: Chromium 159, Firefox 162 and WebKit 27.2, on Dec 31 2026. With a second child beside it, `<rect x="4" width="1" height="6"/>`, Chromium and WebKit clip to that one, and Firefox draws nothing (`tests/operations/effects.js`, a clip by the three `use` and the `g`).

## What the transcription does

Such a child gives nothing, and the others clip, as in Chromium and WebKit: `TheShapeOfAClipPath` in `spec-data/css-masking/20210805/masking.notation`.

## Known elsewhere

Not looked for.
