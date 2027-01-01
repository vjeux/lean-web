# A "to" animation that is frozen

**Section.** SMIL Animation (Recommendation of September 4 2001) 3.3.6, under "How from, to and by attributes affect additive behavior".

## What the text says

"If a to-animation is frozen anywhere within the simple duration (e.g., using a repeatCount of "2.5"), the value for `F(t)` when the animation is frozen is the value computed for the end of the active duration. Even if other, lower priority animations are active while a to-animation is frozen, the value for `F(t)` does not change."

## The problem

No engine keeps the value. Each computes it again from the layers below, which go on.

## A program

```html
<svg width="20" height="20">
  <rect x="1" y="1" width="2" height="2">
    <animate attributeName="x" from="0" to="4" dur="4s"/>
    <animate attributeName="x" to="9" dur="4s" repeatCount=".5" fill="freeze"/>
  </rect>
</svg>
```

The second animation ends at 2 seconds, when the first is at 2, so its value is 2 + (9 − 2) · 0.5 = 5.5. At 3 seconds the text says 5.5 still.

## What browsers do

At 3 seconds the rectangle is at 6 in Chromium 159, Firefox 162 and WebKit 27.2, which is 3 + (9 − 3) · 0.5. On Dec 31 2026 (`tests/operations/animation.js`, two animations: a frozen to animation over one that goes on).

## What the transcription does

The same as the three: `TheEffectOf` in `spec-data/smil-animation/20010904/values.notation`.

## Known elsewhere

Not looked for.
