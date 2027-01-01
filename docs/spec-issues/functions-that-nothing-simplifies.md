# A function that can't be computed yet is returned by no step

**Section.** CSS Values and Units Module Level 4 (Working Draft, Mar 12 2024), 10.10.1 "Simplification", "To simplify a calculation tree", steps 4 to 9.

## What the text says

"4. If _root_ is an operator node that's not one of the calc-operator nodes, and all of its calculation children are numeric values with enough information to compute the operation _root_ represents, return the result … 5. If _root_ is a Min or Max node … 6. If _root_ is a Negate node … 7. … Invert node … 8. … Sum node … 9. … Product node …"

## The problem

`sign(1em)`, `round(5em, 2px)`, `clamp(1px, 2em, 3px)` and the other functions are in none of these steps as long as a relative unit or a percentage is in them. The algorithm ends without a result for them.

## A program

```js
element.style.width = "calc(1px * sign(1em))";
element.style.width; // The text: nothing. Browsers: "calc(1px * sign(1em))".
```

## What browsers do

Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 keep the function with its simplified arguments (`tests/profiles/css/values`, asked on Jan 1 2027).

## What the transcription does

Behind step 4, a function that is neither `min()` nor `max()` is returned as it is, with its children simplified.

## Known elsewhere

Not looked for.
