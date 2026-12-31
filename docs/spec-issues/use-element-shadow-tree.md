# Scripts can't reach the shadow tree of a `use` element

**Section.** SVG 2, 5.5.1 "The use-element shadow tree", 5.5.4 "Animations in use-element shadow trees", 5.5.5 "Event handling in use-element shadow trees" and 5.12.8 "Interface ShadowAnimation".

## What the text says

"The shadow tree is open (inspectable by script), but read-only. Any attempt to directly modify the elements, attributes, and other nodes in the shadow tree must throw a `NoModificationAllowedError`." The same error is asked for when an event listener is added to an element of the tree, when an animation is applied to one, and when a `ShadowAnimation` is changed.

## The problem

No browser gives a script the tree, so none of these errors can happen. `shadowRoot` of a `use` element is null, there is no `SVGUseElementShadowRoot`, no `ShadowAnimation`, and no `correspondingElement`.

## A program

```js
const svg = "http://www.w3.org/2000/svg";
const use = document.createElementNS(svg, "use"), root = document.createElementNS(svg, "svg");
use.setAttribute("href", "#a");
root.innerHTML = '<g id="a"></g>';
root.append(use);
document.body.append(root);
use.shadowRoot; // The text: a ShadowRoot whose mode is "open". Browsers: null.
```

## What browsers do

`null` in Chromium 159, Firefox 162 and WebKit 27.2 (`tests/profiles/svg/svg2-checks`).

## What the transcription does

The tree is there for style, layout, painting and events, and its mode is "closed". The four checks have no steps, since nothing can ask them.

## Known elsewhere

SVG 2 says itself that this part is new since SVG 1.1.
