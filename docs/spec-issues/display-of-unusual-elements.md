# `display` of unusual elements

- **Standard**: CSS Display Module Level 4, Working Draft of Dec 3 2026, appendix B, which “is (currently) non-normative”.
- **Places**: `frameset` among the elements for which “display: contents computes to display: none”, and “All other SVG container elements that are also renderable elements”, for which `contents` “strips the element from the formatting tree”.
- **Not what anybody does**: `getComputedStyle()` of a `frameset` has `display: block` in the three browsers, also with `none`, `contents` and `flex` given to it. And `switch`, which SVG 2 §5.6.3 calls a container element and a renderable element, has `none` for `contents`.
- **Here**: as the browsers have it, in `spec-data/css-display-4/20261203/display.notation` (`TheComputedDisplay`, `IsAnSVGElementWithoutContents`).
- **Profiles**: all.
- **Reported upstream**: not searched yet.
