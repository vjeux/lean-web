# SVG 2 and CSS Transforms 1: the transform that a gradient or a pattern takes from its template

**In:** [SVG 2, 14.1.1](https://svgwg.org/svg2-draft/pservers.html#PaintServerTemplates), "Using paint servers as templates"; [6.6](https://svgwg.org/svg2-draft/styling.html#PresentationAttributes), "Presentation attributes"; [CSS Transforms 1, 7.1](https://www.w3.org/TR/css-transforms-1/#transform-attribute-specificity), "SVG presentation attributes".

## What the text says

“For any of the specified attributes not defined on the current element, the user agent must determine the value of the attribute for the template element and use it as the value for the current element.” `gradientTransform` and `patternTransform` are such attributes, and since SVG 2 also presentation attributes for the property `transform`.

So two things are open. What counts when the element has no attribute, and its style sheet says something? And what of the style of the template, which is no attribute?

## What browsers do

Asked with `tests/operations/transforms.js` on Jan 2 2027, a template that is moved by 2:

| | Chromium 159.0.8154.112 | Firefox 162.0.2 | WebKit 27.2 |
|---|---|---|---|
| the template has the attribute | 2 | 2 | 2 |
| the same, and the element `transform: none` | 2 | 2 | 2 |
| the same, and the element an attribute that is wrong or empty | 2 | 2 | 2 |
| the same, and the element `transform: translate(1px)` | 1 | 1 | 2, a style never counts there |
| the same, and the element `translate: 1px` | 1 | 2 | 2 |
| the template has `transform: translate(2px)` | 2 | 2 | 0 |
| the template has `translate: 2px` | 2 | 0 | 0 |
| the template has the attribute, and a style of 3 | 3 | 3 | 2 |
| the template has the attribute `scale(2)` and an origin | with its origin | with its origin | without an origin |

## What we do

The attribute of the template counts where the element's own transform is `none`, whatever made it so, as in all three. The style of a template isn't taken, and neither is its origin: the text speaks of the attribute. The element's own `translate`, `rotate` and `scale` are in its matrix beside a transform that it has from a template, as they are beside its own one.

`TheTransformThatApplies` in `spec-data/css-transforms/20190214/element.notation`, and `TheTransformOfTheTemplatesOf` in `spec-data/svg2/20261006/painting.notation`.

## What we suggest

Say in SVG 2 whether a template gives the attribute or the computed value of the property, with the origin that belongs to it.
