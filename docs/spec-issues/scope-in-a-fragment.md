# `:scope` stands for a fragment that `querySelectorAll()` is called on, and no browser has it so

**Section.** Selectors Level 4 (Working Draft, Jan 22 2026), 8.5 "The Reference Element Pseudo-class: `:scope`".

## What the text says

"A virtual scoping root is some object representing the root of a document fragment, and can be used in selector patterns to represent other elements' relationships to this scoping root, acting as the parent of any root elements in the document fragment it represents. A virtual scoping root is featureless and cannot be the subject of the selector." Its example: "if you have a DocumentFragment _df_, then `df.querySelectorAll(":scope > .foo")` matches all the `.foo` elements that are 'top-level' in the document fragment".

## The problem

Nobody does that. In a fragment and in a shadow root, `:scope` matches nothing.

## A program

```js
const df = document.createDocumentFragment();
df.append(document.createElement("div"));
df.querySelectorAll(":scope > div").length; // By the text: 1. In all three browsers: 0.
```

## What browsers do

Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 give 0, for a fragment and for a shadow root (`tests/operations/selectors.js`, "a fragment" and "a shadow tree", Jan 1 2027). WPT asserts that, too: `css/selectors/scope-selector.html` says "should not match in document fragment" and "should not match in shadow root".

## What the transcription does

The transcription says what the text says: a scoping root that is the parent of an element is its parent for selectors. The correction takes that step away, in every profile.

## Known elsewhere

Not looked for.
