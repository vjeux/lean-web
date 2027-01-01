# SMIL Animation: the example of links to animations doesn't follow its rules

**In:** [SMIL Animation](https://www.w3.org/TR/2001/REC-smil-animation-20010904/), 3.6.5.

## What the text says

A link to an animation that isn't active seeks the document to "the earliest resolved begin time of the target element". Without a resolved begin time, "just resolve the target animation begin time at current document time".

The example has these, and a link to D:

```html
<animate id="A" begin="10s" .../>
<animate id="B" begin="A.begin+5s" .../>
<animate id="C" begin="click" .../>
<animate id="D" begin="C.begin+5s" .../>
```

- Before the click "activating the hyperlink will have no effect upon the presentation time or upon elements "C" and "D"". By the rule D begins at this moment.
- With a click on C at 25 seconds and another at 60 seconds, the link "will result in the seeking the presentation to 65 seconds". By the rule it seeks to 30, the earliest of the two times.

In front of the example stands that begin times "can be overwritten by subsequent resolutions driven by multiple occurrences of an event (i.e. by restarting)". C restarts at 60, and D doesn't: it has no interval any more when its begin of 65 comes.

## What browsers do

The link begins D before the click in all three: Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 (`tests/operations/timing.js`, asked on Jan 1 2027). After both clicks Firefox seeks to 30. The other two never seek for a link, and begin D again.

## What we do

The rules, as Firefox: D begins at once without a resolved begin, and the link behind both clicks seeks to 30.

## What we suggest

Correct the example: "D" begins at the current time in the first case, and the seek goes to 30 seconds in the second one. Or say in the rule that the latest resolved begin counts.
