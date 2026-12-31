# What a script gets for a `divisor` that nobody gave

**Section.** Filter Effects Module Level 1 (Working Draft of December 18 2018) 9.9, and Interface SVGFEConvolveMatrixElement.

## What the text says

"The initial value is the sum of all values in `kernelMatrix`, with the exception that if the sum is zero, then the divisor is set to 1." And the member `divisor` "corresponds to attribute `divisor`", so `divisor.baseVal` is that initial value: 4 for the kernel `1 1 1 1`.

## The problem

In every engine it is 1, whatever the kernel. The filter itself divides by the sum.

## A program

```html
<svg><filter><feConvolveMatrix order="2" kernelMatrix="1 1 1 1"/></filter></svg>
<script>console.log(document.querySelector("feConvolveMatrix").divisor.baseVal)</script>
```

The text: 4. Browsers: 1.

## What browsers do

1 in Chromium 159, Firefox 162 and WebKit 27.2, for five kernels, on Dec 31 2026 (`tests/operations/effects.js`, the divisor of a kernel).

## What the transcription does

A script gets 1, and the kernel is divided by its sum: `TheInitialValueInASentence` in `spec-data/filter-effects/20181218/functions.notation`, and `TheDivisorOf` in `primitives.notation`.

## Known elsewhere

Not looked for.
