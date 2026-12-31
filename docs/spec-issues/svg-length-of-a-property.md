# A length that reflects a property isn't written back

**Section.** SVG 2 (Candidate Recommendation Snapshot of October 6 2026) §4.5.2: the last step of setting `valueInSpecifiedUnits` and `valueAsString`, of `newValueSpecifiedUnits` and of `convertToSpecifiedUnits`.

## What the text says

"If the SVGLength reflects the base value of a reflected attribute or reflects an element of the base value of a reflected attribute, then reserialize the reflected attribute." Only the step for `value` names the third way as well, "reflects a presentation attribute".

## The problem

`x` of a `rect` is a presentation attribute since SVG 2 made it a property (§4.5.2 names `SVGRectElement.width.baseVal` as its example). So by the four steps `rect.x.baseVal.valueAsString = "3%"` changes the object and not the attribute, and nothing on the screen.

## A program

```html
<svg><rect x="1cm"/></svg>
<script>
const rect = document.querySelector("rect");
rect.x.baseVal.valueAsString = "3%";
console.log(rect.getAttribute("x"));
</script>
```

The text: `1cm`. Browsers: `3%`.

## What browsers do

All four change the attribute in Chromium 159, Firefox 162 and WebKit 27.2, on Dec 31 2026 (`tests/operations/reflecting.js`, a length that is set).

## What the transcription does

The four steps name the presentation attribute as the one for `value` does (`svg-length-of-a-property` in `spec-data/svg2/20261006/corrections.txt`).

## Known elsewhere

Not looked for.
