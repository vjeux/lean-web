# Two filters are accumulated and not replaced

**Section.** Filter Effects Module Level 1, 14.3 "Accumulation".

## What the text says

"Given two filter values V_A and V_B, returns the filter value, V_B."

## The problem

No browser does so. Each function of one is added to that of the other, as Web Animations has it for all values that can be.

## A program

```js
const div = document.body.appendChild(document.createElement("div"));
div.style.filter = "brightness(2)";
const animation = div.animate({ filter: ["brightness(3)", "brightness(3)"] }, { duration: 100, composite: "accumulate" });
animation.pause();
getComputedStyle(div).filter; // The text: brightness(3). Browsers: brightness(4).
```

## What browsers do

The same in Chromium 159, Firefox 162 and WebKit 27.2 for eighteen pairs of values: what both add to the value that changes nothing is added, so `brightness(2)` with `brightness(3)` gives `brightness(4)`, and `opacity(.9)` with `opacity(.8)` gives `opacity(0.7)`. When a function is another one or a URL, the second list stays (`tests/profiles/svg/filters-2`).

## What the transcription does

What browsers do.

## Known elsewhere

Not looked for.
