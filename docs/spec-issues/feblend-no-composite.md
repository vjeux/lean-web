# `no-composite` on `feBlend` does nothing

**Section.** Filter Effects Module Level 1, 9.5 "Filter primitive feBlend".

## What the text says

"If the `no-composite` attribute is present, the specified blend mode must not apply alpha compositing."

## The problem

No browser has the attribute, and the interface `SVGFEBlendElement` has nothing for it.

## A program

```html
<svg width="40" height="40">
  <filter id="f"><feFlood flood-color="blue" flood-opacity=".5" result="b"/>
    <feBlend in="SourceGraphic" in2="b" mode="multiply" no-composite="no-composite"/></filter>
  <rect width="20" height="20" fill="red" fill-opacity=".5" filter="url(#f)"/>
</svg>
```

## What browsers do

The picture is the same with and without the attribute in Chromium 159, Firefox 162 and WebKit 27.2 (`tests/profiles/svg/newer-texts`).

## What the transcription does

What browsers do.

## Known elsewhere

Not looked for.
