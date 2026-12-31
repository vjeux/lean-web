# The items of an animated list can be changed

**Section.** SVG 2 (Candidate Recommendation Snapshot of October 6 2026) §4.5.4, attaching a list element.

## What the text says

The steps set an `SVGLength` of an `animVal` to be read only, and say nothing of the kind for an `SVGNumber`, an `SVGPoint` and an `SVGTransform`.

## The problem

§4.5.1 says that numbers "reflected through the animVal IDL attribute are always read only". By the steps `text.rotate.animVal.getItem(0).value = 9` changes the attribute `rotate`.

## A program

```html
<svg><text rotate="1 2"/><polygon points="1,2"/><g transform="scale(2)"/></svg>
<script>
const [text, polygon, g] = document.querySelector("svg").children;
for (const change of [() => text.rotate.animVal.getItem(0).value = 9, () => polygon.animatedPoints.getItem(0).x = 9, () => g.transform.animVal.getItem(0).setScale(1, 1)])
  try { change(); console.log("changed"); } catch (e) { console.log(e.name); }
</script>
```

## What browsers do

`NoModificationAllowedError` three times in Chromium 159, Firefox 162 and WebKit 27.2, on Dec 31 2026 (`tests/operations/reflecting.js`, the animated list; items of an animated value).

## What the transcription does

An item of an animated list is read only (`svg-items-of-animated-lists` in `spec-data/svg2/20261006/corrections.txt`).

## Known elsewhere

Not looked for.
