# The box of a `use` element that references nothing

**Section.** SVG 2, 8.10 "Bounding boxes".

## What the text says

"Elements in the rendering tree which reference unresolved resources shall still have a bounding box, defined by the position and dimensions specified in their attributes […] For example, the element `<use href="#bad" x="10" y="10"/>` would have a bounding box with an x and y of 10 and a width and height of 0."

## The problem

The algorithm of the same section adds the boxes of what is in the shadow tree to an empty one, and such an element has none. So the algorithm gives 0, 0, 0, 0.

## A program

```js
const root = document.createElementNS("http://www.w3.org/2000/svg", "svg");
document.body.append(root);
root.innerHTML = '<use href="#bad" x="10" y="11"/>';
root.firstChild.getBBox(); // The sentence: 10, 11, 0, 0. Browsers and the algorithm: 0, 0, 0, 0.
```

## What browsers do

0, 0, 0, 0 in Chromium 159, Firefox 162 and WebKit 27.2 (`tests/profiles/svg/svg2-behavior`).

## What the transcription does

The algorithm's box.

## Known elsewhere

Not looked for.
