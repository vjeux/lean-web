# SMIL Animation: three animations that begin together can have no order

**In:** [SMIL Animation](https://www.w3.org/TR/2001/REC-smil-animation-20010904/), 3.5.

## What the text says

Of two animations that start at the same moment: "If one animation is a time dependent of another (e.g., it is specified to begin when another begins), then the time dependent is considered to activate after the syncbase element, and so has higher priority." And if neither depends on the other, "the element that appears first in the document has lower priority".

## The problem

Each rule is about two animations, and together they can go in a circle:

```svg
<rect x="1" width="2" height="2">
  <set id="A" attributeName="x" to="5" begin="C.begin"/>
  <set id="B" attributeName="x" to="6" begin="0s"/>
  <set id="C" attributeName="x" to="7" begin="0s"/>
</rect>
```

A depends on C, so A is above C. A stands in front of B, so B is above A. B stands in front of C, so C is above B. None of the three is on top.

## What browsers do

Chromium 159.0.8154.112 and WebKit 27.2 go by the order of the document alone, and show 7. That is against the first rule, which fails there for two animations, too. Firefox 162.0.2 has both rules, and no fixed answer: of 60 such documents 21 showed 5, 18 showed 6, and 21 showed 7. With a fourth animation all four values came (asked on Jan 1 2027).

## What we do

The first rule holds "in all cases", as the text says, and the second puts the others in their order: each animation is above all that it depends on, and otherwise the one that stands first in the document is below. Of those that could come next, the first in the document does: B, C, A here, so that 5 is shown. Two that depend on each other are in the order of the document. `lean/Run/IntervalsTest.lean` has every way in which four animations can depend on each other.

## What we suggest

Say how the order is made from both rules: repeatedly take, in the order of the document, the first animation that depends on none of those that are left.
