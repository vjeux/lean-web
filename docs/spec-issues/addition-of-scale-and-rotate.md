# CSS Transforms 2: what two values of `scale` or `rotate` are, added or accumulated

**In:** [CSS Transforms 2, 5](https://www.w3.org/TR/css-transforms-2/#individual-transforms), "Individual Transform Properties"; [15](https://www.w3.org/TR/css-transforms-2/#combining-transform-lists), "Addition and accumulation of transform lists".

## What the text says

The animation type of `scale` is “by computed value, but see below for none”, and its computed value is “a list of 3 <number>s”. Two numbers are added as `VA + VB` (CSS Values 4, 5.3.1), so `scale: 3` added to `scale: 3` is `6`, and `scale: 1` added to it, which changes nothing by itself, is `4`. Nothing says of accumulation that it is another one. Section 15 has “accumulation for one-based values”, `VA + VB - 1`, for the functions in a list of `transform`.

The animation type of `rotate` is “as SLERP, but see below for none”. That is a way to interpolate. “If a value type does not define a specific procedure for addition …, its addition operation is simply VB” (CSS Values 4, 3), and its accumulation is the same.

## A program

```html
<div style="scale: 3; rotate: 90deg"></div>
<script>
const added = document.querySelector("div").animate({ scale: ["3", "3"], rotate: ["30deg", "30deg"] }, { duration: 1000, composite: "add" });
added.pause();
const { scale, rotate } = getComputedStyle(document.querySelector("div"));
console.log(scale, rotate);
</script>
```

By the text: `6 30deg`.

## What browsers do

Asked with `tests/operations/combining.js` on Jan 2 2027, each two of eight and of twelve values:

| | Chromium 159.0.8154.112 | Firefox 162.0.2 | WebKit 27.2 |
|---|---|---|---|
| `scale`, added | multiplied: 3 and 3 are 9 | the same | the same |
| `scale`, accumulated | multiplied: 9 | 3 + 3 - 1 = 5 | 5 |
| `rotate` about one axis, added and accumulated, also where the two vectors point in opposite directions | the angles are added: 120deg | the same | the same |
| `rotate` about two axes, added | one rotation behind the other | the same | the second one alone, and -320deg for 400deg |
| `rotate` about two axes, accumulated | one rotation behind the other | the same | the same |

Web-platform-tests asks for the products and for the added angles (`css/css-transforms/animation/scale-composition.html`, `rotate-composition.html`), which all three pass there.

## What we do

What all three do: two values of `scale` are multiplied when one is added to the other, two rotations about one axis have their angles added, and two about different axes that are accumulated stand one behind the other. Where they differ, the text holds: two values of `scale` are accumulated as one-based values, and of two rotations about different axes that are added the second one counts. `AddedIndividualTransform` and `AccumulatedIndividualTransform` in `spec-data/css-transforms-2/20211109/individual-transforms.notation`.

## What we suggest

Say for the three properties that they are added and accumulated as the functions `translate()`, `rotate()` and `scale()` with their values are, in a list.
