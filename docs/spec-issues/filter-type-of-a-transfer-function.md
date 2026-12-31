# `type` of a transfer function reflects an attribute that it doesn't have

**Section.** Filter Effects Module Level 1 (Working Draft of December 18 2018), "Interface SVGComponentTransferFunctionElement".

## What the text says

Of `type`: "Corresponds to attribute in on the given feComponentTransfer element. Takes one of the SVG_FECOMPONENTTRANSFER_TYPE_\* constants defined on this interface."

## The problem

`feFuncR`, `feFuncG`, `feFuncB` and `feFuncA` have no attribute `in`, and the constants are the keywords of `type`. By the words `type.baseVal` would be 0, the value of a type that is unknown, for every one of them.

## A program

```html
<svg><filter><feComponentTransfer><feFuncR type="gamma"/></feComponentTransfer></filter></svg>
<script>console.log(document.querySelector("feFuncR").type.baseVal)</script>
```

The text: 0. Browsers: 5, which is `SVG_FECOMPONENTTRANSFER_TYPE_GAMMA`.

## What browsers do

They read `type`: 5 in Chromium 159 and Firefox 162 (`tests/operations/filters.js`, feFuncR to feFuncA). SVG 1.1 (§15.11) has the same member for the attribute `type`.

## What the transcription does

It reads `type`.

## Known elsewhere

Not looked for.
