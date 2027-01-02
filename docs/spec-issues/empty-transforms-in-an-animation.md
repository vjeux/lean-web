# CSS Transforms 1: an animation to an empty list of transforms

**In:** [CSS Transforms 1, 7.2](https://www.w3.org/TR/css-transforms-1/#svg-syntax), "Syntax of the SVG transform attribute"; [8.1](https://www.w3.org/TR/css-transforms-1/#svg-animate-element), "The animate and set element".

## What the text says

`transform-list` is `wsp* transforms? wsp*`, so an attribute without a transform is a list that is right, and `animate` and `set` can animate the data type `<transform-list>`. `<set attributeName="transform" to=""/>` takes the transforms of its element away, then, and `from="translate(3)" to=""` goes from a translation by 3 to none.

## A program

```html
<svg width="8" height="2"><rect width="2" height="2" transform="translate(1)"><set attributeName="transform" to=""/></rect></svg>
<script>console.log(document.querySelector("rect").getCTM().e);</script>
```

By the text: 0.

## What browsers do

All three log 1: an animation whose `to` or `by` has no transform does nothing (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2; `tests/operations/combining.js`, asked on Jan 2 2027). Chromium and Firefox animate no list of transforms by these two elements at all. WebKit does, and takes an empty list in `from` and in `values`.

It isn't so of every attribute: `<set attributeName="class" to=""/>` empties the class in all three.

## What we do

An animation of a transform is without an effect when its `to` or its `by` has no transform: `IsAnEndWithoutTransforms` in `spec-data/css-transforms/20190214/animations.notation`. An empty list in `from` and in `values` counts, as the text says and as in WebKit.

## What we suggest

Say what an animation does whose value is a list without a transform.
