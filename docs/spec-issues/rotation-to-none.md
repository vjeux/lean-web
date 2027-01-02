# CSS Transforms 2: the axis of a rotation by 0 that goes to `none`

**In:** [CSS Transforms 2, 5](https://www.w3.org/TR/css-transforms-2/#individual-transforms), "Individual Transform Properties"; [14](https://www.w3.org/TR/css-transforms-2/#interpolation-of-transform-functions), "Interpolation of primitives and derived transform functions".

## What the text says

Between `rotate: x 0deg` and `rotate: none`, “the value none is replaced by the equivalent identity value (… 0deg for rotate …)”. Two rotations are interpolated by the angle, and “the rotation vector of the non-zero angle is used or (0, 0, 1) if both angles are zero”. So it is a rotation about the z axis, which is written `0deg`.

## A program

```html
<div></div>
<script>
const moved = document.querySelector("div").animate([{ rotate: "x 0deg" }, { rotate: "none" }], 1000);
moved.pause();
console.log(getComputedStyle(document.querySelector("div")).rotate);
</script>
```

By the text: `0deg`.

## What browsers do

All three log `x 0deg`, and `0.707 0.707 0 0deg` from `1 1 0 0deg` (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2; `tests/operations/combining.js`, asked on Jan 2 2027). Nothing that is drawn differs. Between `none` and `x 0deg`, the other way around, WebKit has `0deg` as the text says, and the other two have `x 0deg`; between `x 0deg` and `0deg`, Chromium and Firefox have `0deg` and WebKit has `x 0deg`.

## What we do

A rotation by 0 that goes to `none` keeps its axis, as in all three. In all other cases it is the text's: `InterpolatedIndividualTransform` in `spec-data/css-transforms-2/20211109/individual-transforms.notation`.

## What we suggest

Say that `none` is a rotation by 0 about the axis of the other value.
