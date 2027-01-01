# SMIL Animation: wrong `keyTimes` of an animation without a duration

**In:** [SMIL Animation](https://www.w3.org/TR/2001/REC-smil-animation-20010904/), 3.2.3, and [SVG Animations 2](https://svgwg.org/specs/animations/), `keyTimes`.

## What the text says

"If there are any errors in the `keyTimes` specification (bad values, too many or too few values), the animation will have no effect. If the simple duration is indefinite, any `keyTimes` specification will be ignored." SVG Animations has both sentences too.

So this animation shows its first value, 5, for ever, since an attribute that is ignored has no errors:

```svg
<rect x="1" width="2" height="2"><animate attributeName="x" values="5;6;7" keyTimes="x"/></rect>
```

## What browsers do

All three leave it without an effect, and show 1 (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2; `tests/operations/timing.js`, no duration, and a word behind it, asked on Jan 1 2027). Nor do they ignore right ones: with `keyTimes="0;0;1"` the value 5 has no time at all, and all three show 6.

## What we do

The same as browsers: `keyTimes` counts without a duration as with one. The value is the one at the time 0, as for every animation without a duration.

## What we suggest

Leave the second sentence out.
