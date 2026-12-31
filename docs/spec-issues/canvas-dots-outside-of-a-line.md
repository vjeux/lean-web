# A canvas has a dot where a line ends

**Section**: HTML (Review Draft of July 2026) §4.12.5.1.4 Line styles, “trace a path”, substeps 8.8 to 8.18.

**What the text says.** A dash of length 0 is a point with two caps. Substep 8.10 goes on to the next subpath when “_position_ is greater than _subpath width_”, and 8.16 passes by a gap when “_position_ is less than zero”, before 8.17 sets “let _start_ be zero” for a gap that began in front of the line.

**The problem.** Three dots come where no browser has one, all at the ends of a line:

- A dash of length 0 at _subpath width_ isn't beyond the end, so there is a dot at the last point.
- A gap that begins in front of the line and ends in it is cut at 0, with the state still *off* when all dashes had length 0. So a dot is placed at the start.
- A gap that ends at 0 isn't less than zero, and cuts the line at 0 with a dash in front of it, of which nothing is on the line.

**A program.** On a page with `<canvas width=60 height=20></canvas>`:

```js
const context = document.querySelector("canvas").getContext("2d");
context.lineWidth = 4; context.lineCap = "square"; context.setLineDash([0, 10]);
const shown = (length) => {
  context.clearRect(0, 0, 60, 20);
  context.beginPath(); context.moveTo(10, 10); context.lineTo(10 + length, 10); context.stroke();
  return [10, 15, 20, 25, 30, 35, 40].filter((x) => context.getImageData(x, 10, 1, 1).data[3]).join();
};
console.log(shown(20), shown(21));
context.lineDashOffset = 5; console.log(shown(21));
```

**What browsers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 log `10,20 10,20,30` and `15,25`: no dot at 30 where the line ends there, and none at 10 with the offset. By the text the first would have one more at 30, and the last one at 10. WebKit 27.2 has the same for the four cases of `tests/profiles/canvas/strokes` about it. They were run on Dec 31 2026.

**What the transcription does.** A dash of length 0 at the end of a line is none; a gap that ends at the start of a line is passed by; and one that began in front of the line places no point (`spec-data/html/2026-07/corrections.txt`, `canvas-dots-outside-of-a-line`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The Web Platform Tests of Dec 28 2026 have no test of dashes among those of line styles. In [2013](https://lists.whatwg.org/pipermail/whatwg-whatwg.org/2013-October/083558.html) the stroke was discussed as four stages, dashes first; the ends of a line aren't mentioned there. A search of the web on Dec 31 2026 found nothing about these dots; the issues of whatwg/html were not searched.
