# The boxes of `defs`, of a hidden group, of what is hidden itself, and of what is in no document

**Section.** SVG 2 (Candidate Recommendation Snapshot of October 6 2026) §8.10, the prose, the example and the algorithm.

## What the text says

The prose: “Even if an element is not in the rendering tree – due to it being ‘display: none’, within a ‘defs’ element, not usually rendered like a ‘symbol’ element or not currently present in the document tree – it still has a bounding box. A call to getBBox on the element will return the same rectangle as if the element were rendered. However, an element that is not in the rendering tree does not contribute to the bounding box of any ancestor element.”

The table behind the example gives {0, 0, 0, 0} for the `defs` with the id `defs-1`, whose only child is a `rect`, and {10, 10, 100, 100} for the group `group-2`, which has `display: none` and a `rect` in it. The algorithm leaves out a child that "is not rendered". A child of `defs` is not rendered, and neither is a child of a hidden group.

## The problem

By the algorithm both boxes are empty, by the prose the group has one, and the table has one of each.

## A program

```html
<svg><defs><rect x="2" y="2" width="4" height="4"/></defs><g display="none"><rect x="1" y="1" width="9" height="9"/></g><symbol><rect x="1" y="1" width="9" height="9"/></symbol><rect display="none" x="1" y="1" width="9" height="9"/></svg>
<script>for (const one of document.querySelector("svg").children) { const b = one.getBBox(); console.log(b.x, b.y, b.width, b.height); }</script>
```

By the table: `0 0 0 0` and `1 1 9 9`, and by the prose the last one is `1 1 9 9`.

## What browsers do

- A shape, a text, an `image`, a `use` or an `svg` with `display: none` has an empty box in all three, and so have a `rect`, a `path` and a group in no document (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2; `tests/operations/boxes.js`, asked on Jan 1 2027).
- Of `defs`, a hidden group and a `symbol` Chromium counts the children. Firefox and WebKit count none.
- A `rect` in one of these has its box in Chromium and WebKit, and none in Firefox. The same holds for a group in `defs`, in a `symbol`, in a `clipPath`, a `mask`, a `pattern` and a `marker`.

Web-platform-tests asserts that a `symbol`, a hidden group and a hidden `rect` have an empty box, and that the `rect` in the first two has its own (`svg/types/scripted/SVGGraphicsElement.getBBox-06.html`). It says of the last but one that it contradicts the prose, and that the working group has to decide.

## What the transcription does

What web-platform-tests asserts: a child that isn't drawn is left out of the box of every container, and what is hidden itself has an empty box. What is in no document has one, too, as in all three browsers; web-platform-tests asks it only of a `rect` without a size. The steps are `IsLeftOutOfTheBoxOf` in `spec-data/svg2/20261006/structure.notation` and `SVGGraphicsElement.getBBox` in `types.notation`.

## What we suggest

Say in the prose what the algorithm says, take {0, 0, 0, 0} into the table for `group-2`, and say whether an element with `display: none` has a box.
