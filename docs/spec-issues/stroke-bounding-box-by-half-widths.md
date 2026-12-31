# CSS Masking computes the stroke bounding box from half of the stroke width, and browsers take what the stroke covers

**Section.** CSS Masking Module Level 1, appendix B "Compute stroke bounding box".

## What the text says

"Let _delta_ be the inflation value initialized to the half of the stroke-width." For a miter join, "multiply _delta_ with _miter_", the value of `stroke-miterlimit`, and then "Inflate _box_ with the value of _delta_."

## The problem

SVG 2 defines the stroke bounding box, too (8.10): the tightest rectangle around the fill and the stroke shape. The two differ as soon as a join is a miter: with `stroke-width: 4` the box of CSS Masking is `2 * 4 = 8` larger on every side, whatever the angles are.

## A program

```html
<svg width="40" height="40">
  <path d="M20 10L30 30H10Z" fill="red" stroke="blue" stroke-width="4" style="clip-path: inset(50% 0 0 0) stroke-box"/>
</svg>
```

By CSS Masking the box is from 2 to 38 and its middle at 20. By SVG 2 it is from 5.53 to 32 and its middle at 18.76.

## What browsers do

The clip begins between 18 and 19 in Chromium 159, Firefox 162 and WebKit 27.2: they take what the stroke covers. With `stroke-miterlimit="1"` and with `stroke-linejoin: round`, it is where the shape without miters has its middle. (`tests/profiles/svg/masks-3`, "stroke-box, …")

## What the transcription does

What browsers do and SVG 2 says: `stroke-box` is SVG 2's stroke bounding box.

