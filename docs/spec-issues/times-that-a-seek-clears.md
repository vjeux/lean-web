# The times that a seek takes away

**Section.** SMIL Animation (Recommendation of September 4 2001) 3.6.5, which SVG Animations Level 2 (Editor's Draft of December 14 2026) makes normative for `setCurrentTime()`.

## What the text says

"Seeking backwards will rewind any animations active during the seek interval and will turn off any animations that are resolved to begin at a time after the seeked-to time. Note that resolved begin times (e.g. a begin associated with an event) are not cleared or lost by seeking to an earlier time."

## The problem

SMIL 3.0 says the opposite under "Hyperlinks and timing": a begin time that comes of an event or a method goes when the document is seeked to a time in front of it. Web-platform-tests asserts that for the methods, with SMIL 3.0 as its source, in `svg/animations/seek-to-zero-clears-stale-instance-times.html` and `backwards-seek-resets-dynamic-begin-times.html`.

## A program

```html
<svg width="20" height="20">
  <rect x="1" y="1" width="2" height="2">
    <animate attributeName="x" from="0" to="8" begin="indefinite" dur="4s"/>
  </rect>
</svg>
<script>
  const svg = document.querySelector("svg"), animate = document.querySelector("animate");
  svg.pauseAnimations(); svg.setCurrentTime(2); animate.beginElement();
  svg.setCurrentTime(1); svg.setCurrentTime(3);
</script>
```

By SMIL Animation the rectangle is at 2 in the end and `getStartTime()` is 2. By SMIL 3.0 and the tests it is at 1, and `getStartTime()` throws an *InvalidStateError*.

## What browsers do

WebKit 27.2 clears the begins of methods. Chromium 159 and Firefox 162 keep them, and fail the two tests. All three keep the begin that a click gave. Of the ends, Firefox clears all and WebKit those of methods; Chromium keeps them. On Jan 1 2027 (`tests/operations/animation.js`, script: back behind a beginElement, script: back behind a click, beginElementAt 2, and back in front of it, and six more).

## What the transcription does

What the tests assert: the times of `beginElement()`, `beginElementAt()`, `endElement()` and `endElementAt()` go, and those of events stay, as SMIL Animation says: `DoesATimeStay` in `spec-data/smil-animation/20010904/timing.notation`.

## Known elsewhere

Mozilla's [bug 2098601](https://bugzilla.mozilla.org/show_bug.cgi?id=2098601), open, is about Firefox.
