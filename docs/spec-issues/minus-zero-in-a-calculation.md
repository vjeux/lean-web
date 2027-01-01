# `-0` in a calculation is a negative zero

**Section.** CSS Values and Units Module Level 4 (Working Draft, Mar 12 2024), 10.9.1 "Infinities, NaN, and Signed Zero".

## What the text says

"Signed zeros (indicated here as 0⁺ or 0⁻) can not be written directly in CSS; 0, +0 and -0 all produce the standard "unsigned" zero, which is considered positive (0⁺) for the purposes of these rules."

## The problem

All three browsers keep the sign of `-0` in a math function.

## A program

```js
element.style.width = "calc(1px * (1 / min(0, -0)))";
element.style.width; // The text: "calc(infinity * 1px)". Browsers: "calc(-infinity * 1px)".
```

## What browsers do

Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 give `calc(-infinity * 1px)` (`tests/profiles/css/values`, asked on Jan 1 2027), and WPT's `css/css-values/signed-zero.html` asserts a negative zero for `calc(-0)`, `calc(-0 * 1)` and `min(-0, 0)`.

## What the transcription does

A number token whose value is 0 with a minus sign is 0⁻ in a calculation.

## Known elsewhere

Not looked for.
