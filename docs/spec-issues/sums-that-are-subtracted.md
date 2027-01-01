# A sum that is subtracted stays in parentheses

**Section.** CSS Values and Units Module Level 4 (Working Draft, Mar 12 2024), 10.10.1 "Simplification", "To simplify a calculation tree", step 6.

## What the text says

"If _root_ is a Negate node: If _root_'s child is a numeric value, return an equivalent numeric value, but with the value negated (0 - value). If _root_'s child is a Negate node, return the child's child. Return _root_."

## The problem

`1px - (2em - 3px)` is a Sum of `1px` and a Negate node with a Sum in it. A Negate node is no Sum, so its children don't join those around it, and the value is `calc(1px - (2em - 3px))`. For a product the text does it: step 9.3 multiplies the children of a Sum by a number, so `1px + -1 * (2em - 3px)` is `calc(-2em + 4px)`.

## A program

```js
element.style.width = "calc(1px - (2em - 3px))";
element.style.width; // The text: "calc(1px - (2em - 3px))". Browsers: "calc(-2em + 4px)".
```

## What browsers do

Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 give `calc(-2em + 4px)`, and `calc(-3em + 2px)` for `calc(1px - (1em - (1px - 2em)))` (`tests/profiles/css/values`, asked on Jan 1 2027).

## What the transcription does

A Negate node whose child is a Sum of numeric values is that Sum with each of them negated, as step 9.3 does for a number.

## Known elsewhere

Not looked for.
