# SMIL Animation: white space around `from`, `to` and `by`

**In:** [SMIL Animation](https://www.w3.org/TR/2001/REC-smil-animation-20010904/), 3.2.2, "Animation function values"; [SVG Animations](https://svgwg.org/specs/animations/), "Attributes that define animation values over time".

## What the text says

Both texts, of the values of an animation: "Leading and trailing white space, and white space before and after semicolon separators, will be ignored."

## The problem

It can be read of `values` alone, whose separators it names, or of `from`, `to` and `by` as well, which the sentence in front of it and the one behind it are about.

## What browsers do

They leave out the white space around each value of `values`, and hand the text of `from`, `to` and `by` as it stands to the rules of the attribute (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2; `tests/operations/sandwich.js`, asked on Jan 1 2027):

- A string keeps it. `<animate attributeName="class" from=" a " to=" b " dur="4s"/>` gives the class `" a "`, and so do `in`, `result`, `href` and `target`; `values=" a ; b "` gives `"a"`.
- A word of an attribute that is no presentation attribute isn't one with white space around it ([words-in-attributes](words-in-attributes.md)), so an animation of `gradientUnits` or `spreadMethod` with `to=" repeat "` has no effect, and one with `values=" pad ; repeat "` has.
- Numbers, lengths, points, colors and the words of properties can have white space around them anyway.

## What we do

The same as browsers.

## What we suggest

Say "around each value of `values`", and that the other three are parsed as the attribute is.
