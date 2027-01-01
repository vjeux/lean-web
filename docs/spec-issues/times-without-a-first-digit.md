# SMIL Animation: `.5s` is no time, and every browser takes it

**In:** [SMIL Animation](https://www.w3.org/TR/2001/REC-smil-animation-20010904/), 3.6.7, "Clock values".

## What the text says

`Timecount-value ::= Timecount ("." Fraction)? (Metric)?` and `Timecount ::= DIGIT+`. So a time has a digit in front of its point, and `dur=".5s"` is an error, as `dur="5 s"` is.

## What browsers do

All three take it for half a second, in `dur` and in `begin`, also `.5` and `.5min`, and behind a sign, as in `begin="b.begin+.5s"` (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2; `tests/operations/animation.js` and `timing.js`, asked on Jan 1 2027). None of the three takes `0:0.5` or `00:.5`, which have too few digits as well.

## What we do

The same as browsers.

## What we suggest

`Timecount-value ::= (Timecount ("." Fraction)? | "." Fraction) (Metric)?`
