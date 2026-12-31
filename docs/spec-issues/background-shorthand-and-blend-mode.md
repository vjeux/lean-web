# The shorthand `background` leaves `background-blend-mode` as it is in every browser

**Section.** Compositing and Blending Level 1, 3.4.3 "The background-blend-mode property".

## What the text says

"If the background shorthand is used, the background-blend-mode property for that element must be reset to its initial value."

## A program

```js
const box = document.body.appendChild(document.createElement("div"));
box.style.cssText = "background-blend-mode: multiply; background: red";
getComputedStyle(box).backgroundBlendMode; // The text: normal. Browsers: multiply.
```

## What browsers do

The property keeps its value in Chromium 159, Firefox 162 and WebKit 27.2, in the style and in what is drawn (`tests/profiles/svg/blending`, "after the shorthand" and "reset by the shorthand").

## What the transcription does

What browsers do: the property keeps its value.

## Known elsewhere

Not looked for.
