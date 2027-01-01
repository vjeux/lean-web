# SMIL Animation: which `!important` rules stand above an animation

**In:** [SMIL Animation](https://www.w3.org/TR/2001/REC-smil-animation-20010904/), 3.5, "The animation sandwich model".

## What the text says

"This means that the effect of animation overrides all style sheet rules, except for user rules with the !important property."

## The problem

CSS Cascading, 6.1, puts all declarations with `!important` above animations: those of the user, of the user agent, and of the author. SVG Animations follows it: an animation of a property is a declaration of the origin of animations.

## What browsers do

`<rect style="width: 9px !important"><animate attributeName="width" to="2" dur="4s"/></rect>` stays 9 pixels wide in all three (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2; `tests/operations/animation.js`, asked on Jan 1 2027).

## What we do

The same, as CSS Cascading has it.

## What we suggest

"… except for rules with the !important property", with a reference to the cascade.
