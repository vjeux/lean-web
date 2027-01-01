# SVG 2: a gradient with an animation in it loses the stops of its template

**In:** [SVG 2, 14.1.1](https://svgwg.org/svg2-draft/pservers.html#PaintServerTemplates).

## What the text says

"if the current element does not have any child content other than descriptive elements, than the child content of the template element is cloned to replace it". Descriptive elements are `desc`, `title` and `metadata`.

So this gradient has content, no stops, and paints nothing:

```svg
<linearGradient id="q"><stop stop-color="blue"/></linearGradient>
<linearGradient id="p" href="#q"><set attributeName="x2" to="2"/></linearGradient>
```

## What browsers do

All three paint it blue, and so they do with a `script`, a `style`, a `rect` or an element that they don't know in place of the `set`: only a `stop` counts as the content of a gradient (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2; `tests/operations/paints.js`, asked on Jan 1 2027). SVG 1.1 said so: "If this element has no defined gradient stops, and the referenced element does (possibly due to its own 'xlink:href' attribute), then this element inherits the gradient stop from the referenced element" (13.2.2).

For a `pattern` they don't agree: in Firefox only what can be painted counts as content, and in the other two every element, a `title` too.

## What we do

A gradient's content is its `stop` elements, as in all browsers. A pattern's is what the text says.

## What we suggest

Say for a gradient that it takes the stops of its template when it has no `stop`, and leave out the animation elements where a pattern's content is looked for.
