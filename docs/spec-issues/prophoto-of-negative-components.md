# A negative component of `prophoto-rgb` has no linear light

**Section.** CSS Color Module Level 4 (Candidate Recommendation Draft, Dec 17 2026), 10.7 "The Predefined ProPhoto RGB Color Space: the prophoto-rgb keyword".

## What the text says

```js
const E = 16/512;
let sign = c < 0? -1 : 1;
let abs = Math.abs(c);
if (abs <= E) { cl = c / 16; } else { cl = sign * Math.pow(c, 1.8); }
```

## The problem

`Math.pow` gets `c` and not `abs`, and a negative number to the power of 1.8 is NaN in ECMA-262. The same transfer function for `srgb` (10.2) and `lin_ProPhoto` in the sample code of section 19 take `abs`.

## A program

```js
getComputedStyle(document.body).color; // With `color: color(from color(prophoto-rgb -0.5 0.2 0.3) xyz-d50 x y z)`.
// The text: NaN for the three components. Browsers: color(xyz-d50 -0.218 -0.0434 0.0945).
```

## What browsers do

Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 go on with the sign: for the red of −0.5 they give −0.2180 as X, for −1 −0.7866 or −0.7867 (`tests/profiles/css/prophoto`, asked on Jan 1 2027).

## What the transcription does

`TheTransferOf` takes the size of a component and gives the result its sign, for all color spaces alike.

## Known elsewhere

Not looked for.
