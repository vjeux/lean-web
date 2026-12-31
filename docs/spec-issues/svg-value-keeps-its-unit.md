# A `value` that is set keeps the unit

**Section.** SVG 2 (Candidate Recommendation Snapshot of October 6 2026) §4.5.2, `value` of `SVGLength`, and §4.5.3, `value` of `SVGAngle`: step 3 of setting it.

## What the text says

"Set the SVGLength's value to a \<number\> whose value is _value_." So the unit is gone: of `x="1in"`, set to 48, the attribute becomes `48`.

## The problem

Every engine gives the new value in the old unit: `0.5in`.

## A program

```html
<svg><rect x="1in"/><marker orient="1rad"/></svg>
<script>
const [rect, marker] = document.querySelector("svg").children;
rect.x.baseVal.value = 48;
marker.orientAngle.baseVal.value = 90;
console.log(rect.getAttribute("x"), marker.getAttribute("orient"));
</script>
```

The text: `48 90`. Browsers: `0.5in 1.5708rad`, and WebKit `1.570796rad`.

## What browsers do

They keep the unit, a percentage and `em` and `rem` too, in Chromium 159, Firefox 162 and WebKit 27.2, on Dec 31 2026 (`tests/operations/reflecting.js`, sixteen lengths and angles whose value is set).

## What the transcription does

The same (`svg-value-keeps-its-unit` in `spec-data/svg2/20261006/corrections.txt`): `InTheUnitOf` in `values.notation`.

## Known elsewhere

[w3c/svgwg#1217](https://github.com/w3c/svgwg/issues/1217) and [#1223](https://github.com/w3c/svgwg/issues/1223) are about the same steps.
