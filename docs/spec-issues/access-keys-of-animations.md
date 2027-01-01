# Access keys of animations

**Section.** SMIL Animation (Recommendation of September 4 2001) 3.6.7, under "AccessKey values", with SVG Animations Level 2 (Editor's Draft of December 14 2026), `begin`.

## What the text says

`begin="accessKey(a)"` is a time of its own kind. "The time value is defined as the time that the access key character is input by the user."

## The problem

No engine has them, and web-platform-tests asserts that nothing begins. A test that is called tentative says: "SVG Animations still defines accessKey-value. No browser implements it, and https://github.com/w3c/svgwg/issues/1262 proposes removing it." A manual test of the older suite of SVG 1.1 there, `svg/import/animate-elem-60-t-manual.svg`, still asks for them.

## A program

```html
<svg width="20" height="20">
  <rect width="10" height="10">
    <set attributeName="width" to="20" begin="accessKey(a)"/>
  </rect>
</svg>
```

After a key press of `a` the width should be 20.

## What browsers do

The width stays 10, and `getStartTime()` throws an *InvalidStateError*: web-platform-tests of December 28 2026, `svg/animations/begin-end-accesskey-keypress.tentative.html`. Nor is `accessKey(a)` the name of an event (`begin-end-accesskey-not-event-name.html`).

## What the transcription does

The value is read as the text says and counts as one that is not resolved yet, and nothing tells an animation of a character: no text calls `WhenACharacterIsInput` in `spec-data/smil-animation/20010904/timing.notation`.

## Known elsewhere

[w3c/svgwg#1262](https://github.com/w3c/svgwg/issues/1262), as the test names it.
