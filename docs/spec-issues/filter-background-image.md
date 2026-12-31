# `BackgroundImage` and `BackgroundAlpha` are no inputs of a filter

**Section.** Filter Effects Module Level 1, 9.2 "Common filter primitive attributes", appendix A "The deprecated enable-background property".

## What the text says

"This keyword represents the back drop defined by the current isolation group behind the filter region at the time that the filter element was invoked."

## The problem

No browser gives a filter what is behind its element.

## A program

```html
<svg width="40" height="40">
  <rect width="40" height="40" fill="blue"/>
  <filter id="f"><feOffset in="BackgroundImage"/></filter>
  <rect x="10" y="10" width="20" height="20" fill="red" filter="url(#f)"/>
</svg>
```

The text: the square shows blue. Browsers: red.

## What browsers do

In the first primitive the keyword gives the element's own picture in Chromium 159, Firefox 162 and WebKit 27.2. In a later one it does so too in Firefox and WebKit. In Chromium it gives the result of the primitive before, as any name does that is not there (`tests/profiles/svg/filters`).

## What the transcription does

What the text says of a name that is not there: the result of the primitive before.

## Known elsewhere

Not looked for.
