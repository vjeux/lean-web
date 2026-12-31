# A mask that refers to nothing hides an element by the text, and nothing of SVG in a browser

**Section.** CSS Masking Module Level 1, 7.1 "Mask Image Source: the mask-image property".

## What the text says

"A mask reference that is an empty image (zero width or zero height), that fails to download, is not a reference to an mask element, is non-existent, or that cannot be displayed (e.g. because it is not in a supported image format) still counts as an image layer of transparent black."

So an element with `mask: url(#nothing)` isn't visible.

## A program

```html
<svg width="40" height="40"><rect width="20" height="20" fill="red" mask="url(#nothing)"/></svg>
```

## What browsers do

The rectangle is drawn as if there was no mask in Chromium 159, Firefox 162 and WebKit 27.2, also when the reference is to another element than a `mask`, and when the image of `mask-image` can't be read. A box of CSS with `mask-image: url(#nothing)` isn't drawn in any of the three. (`tests/profiles/svg/masks`, "wrong reference"; `masks-2`, "reference nowhere"; `masks-3`, "wrong image")

## What the transcription does

What browsers do: on an element of SVG, one layer with a reference to nothing is no mask.

