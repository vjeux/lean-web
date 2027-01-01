# The serialization of an infinite length has no closing parenthesis

**Section.** CSS Values and Units Module Level 4 (Working Draft, Mar 12 2024), 10.13 "Serialization", "To serialize a math function", step 2.

## What the text says

"If _fn_ represents an infinite or NaN value: Let _s_ be the string "calc(". Serialize the keyword infinity, -infinity, or NaN, as appropriate to represent the value, and append it to _s_. If _fn_'s type is anything other than «[ ]» …, append " * " to _s_. Create a numeric value in the canonical unit for _fn_'s type …, with a value of 1. Serialize this numeric value and append it to _s_. Return _s_."

## The problem

The parenthesis that "calc(" opens is never closed: the result is `calc(infinity * 1px`. Step 5, which appends ")", is for the other values.

## A program

```js
element.style.width = "calc(infinity * 1px)";
element.style.width; // The text: "calc(infinity * 1px". Browsers: "calc(infinity * 1px)".
```

## What browsers do

Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 close it (`tests/profiles/css/values`, asked on Jan 1 2027), and WPT's `css/css-values/calc-infinity-nan-serialize-length.html` asserts it.

## What the transcription does

")" is appended before _s_ is returned.

## Known elsewhere

Not looked for.
