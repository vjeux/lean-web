# SVG 2: the size of a nested `svg`, a `symbol` and a `use` is that of their attributes

**In:** [SVG 2](https://www.w3.org/TR/2026/CRD-SVG2-20261006/), §6.6 (the table of presentation attributes), §7.8, §5.5 and §5.5.2.

## What the text says

The table of §6.6 has “height, width, x, y” for “'foreignObject', 'image', 'rect', 'svg', 'symbol', and 'use'”. §7.8 says: “they are used to size 'rect', 'image', 'foreignObject', and the outermost 'svg' element. All of these elements have 'width' and 'height' presentation attributes.” §5.5 says of `use` that “The x, y, width and height geometric properties specify the positioning of the referenced element”.

So with §6.6 and §5.5 this inner drawing is 10 wide, since a rule beats a presentation attribute:

```svg
<style>#e { width: 10px; height: 5px }</style>
<svg id="e" width="40" height="20"><rect width="100%" height="100%"/></svg>
```

With §7.8 it is 40 wide, and `getComputedStyle` of `<svg width="40"/>` says `auto` where it stands in another `svg`.

## What browsers do

All three give the rectangle 40 and 20, and `width` computes to `10px`, which sizes nothing. Without the rule `width` of an inner `svg` and of a `use` computes to `auto`, whatever the attribute says (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2 (Playwright's build 2413); `tests/operations/styling.js`, asked on Jan 2 2027). A `width` in a style of a `use` doesn't change the size of what it shows either. `x` and `y` are presentation attributes of all six elements in Chromium and WebKit, and of none but `rect`, `image`, `foreignObject`, `use` and the outermost `svg` in Firefox. Of a `symbol` in no `use` Chromium alone has `width` and `height` as properties.

## What we do

As §7.8 says and all three do: `width` and `height` are presentation attributes of `rect`, `image`, `foreignObject` and the outermost `svg` (`IsSizedByItsProperties`), and the others have the size of their attributes, animated or not.

## What we suggest

Take `symbol`, `use` and the inner `svg` out of that row for `width` and `height`, and say in §5.5 that the attributes count.
