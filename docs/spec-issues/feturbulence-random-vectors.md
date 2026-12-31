# The noise of `feTurbulence` keeps its long random vectors

**Section.** Filter Effects Module Level 1, 9.21 "Filter primitive feTurbulence", the code of `init`.

## What the text says

```c
if (s > 1) {
    i--; // discard the current random vector; try it again.
    continue;
}
```

SVG 1.1 has the same code without these lines.

## The problem

No browser has the change, and it changes every picture: each vector behind the first one that is left out is another one.

## A program

```html
<svg width="40" height="40">
  <filter id="f" x="0" y="0" width="40" height="40" filterUnits="userSpaceOnUse" color-interpolation-filters="sRGB">
    <feTurbulence type="fractalNoise" baseFrequency=".05"/></filter>
  <rect width="40" height="40" filter="url(#f)"/>
</svg>
```

At the pixel (33, 12) the text's code gives the color 112, 144, 122 with the opacity 146, and SVG 1.1's 152, 156, 139 with 170.

## What browsers do

What SVG 1.1's code gives. In Firefox 162 the point of a pixel is its corner: of 24 pixels that were compared, 20 differ from the code by 1 at most in each number, and the other four, which have an opacity below 35 of 255, by 2 or 5. Chromium 159 and WebKit 27.2 take a point that is one pixel further to the right and down (`tests/profiles/svg/filters`).

## What the transcription does

The code of SVG 1.1.

## Known elsewhere

Not looked for.
