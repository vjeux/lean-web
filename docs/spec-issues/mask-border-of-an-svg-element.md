# No browser gives an element of SVG a mask border

**Section.** CSS Masking Module Level 1, 8 "Border-Box Mask".

## What the text says

The properties of `mask-border` apply to "All elements. In SVG, it applies to container elements excluding the defs element, all graphics elements and the use element".

## What browsers do

`<rect style="-webkit-mask-box-image: … 3 fill / 6px; mask-border: … 3 fill / 6px">` is drawn as without it in Chromium 159, Firefox 162 and WebKit 27.2. The same on a box of CSS masks it in Chromium and WebKit, as `-webkit-mask-box-image` in Chromium. (`tests/profiles/svg/masks-3`, "mask border", "slice fill")

## What the transcription does

What browsers do: `mask-border` of an element of SVG changes nothing.

