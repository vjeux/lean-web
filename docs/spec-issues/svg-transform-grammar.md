# CSS Transforms 1: the grammar of SVG's `transform` attribute

**In:** [CSS Transforms 1, 7.2](https://www.w3.org/TR/css-transforms-1/#svg-syntax), "Syntax of the SVG transform attribute".

## What the text says

The grammar for a list is `transform | transform comma-wsp transforms`, and `comma-wsp` is `(wsp+ comma? wsp*) | (comma wsp*)`, so something has to stand between two transforms. The production for `skewX` is `"skewY" wsp* "(" wsp* number wsp* ")"`, with the name of the one after it. And `wsp` is “Either a U+000A LINE FEED, U+000D CARRIAGE RETURN, U+0009 CHARACTER TABULATION, or U+0020 SPACE”.

## A program

```html
<svg width="8" height="4"><rect width="4" height="2"/></svg>
<script>
const e = document.querySelector("rect");
for (const t of ["translate(1)scale(2)", "skewX(45)", "translate(1)\fscale(2)"]) {
  e.setAttribute("transform", t);
  console.log(e.transform.baseVal.length);
}
</script>
```

By the text: `0 0 0`, each of the three being an error.

## What browsers do

All three log `2 1 2` (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2; `tests/operations/transforms.js`, asked on Jan 2 2027). Of the 40 texts of that script this is all that they do otherwise together. Firefox alone also takes two commas between two transforms.

## What we do

The same as browsers, by the corrections `svg-transform-grammar` in `spec-data/css-transforms/20190214/corrections.txt`.

## What we suggest

Make the separator optional, write `"skewX"` in the production for it, and take the white space of SVG 2's other attributes, which has the form feed.
