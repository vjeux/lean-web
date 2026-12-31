# The stroke of a rectangle without a width has joins at its ends

**Section**: HTML (Review Draft of July 2026) §4.12.5.1.11 Drawing rectangles to the bitmap, `strokeRect()`.

**What the text says.** “If just one of either _w_ or _h_ is zero, then the path has a single subpath consisting of two points, with coordinates (_x_, _y_) and (_x_+_w_, _y_+_h_), in that order, connected by a single straight line.” Only for a rectangle with both sizes does it mark the subpath as closed.

**The problem.** An open line has caps at its ends. All browsers draw a closed one, which has joins there: `lineCap` changes nothing, and `lineJoin` does.

**A program.** On a page with `<canvas width=60 height=60></canvas>`:

```js
const context = document.querySelector("canvas").getContext("2d");
const alpha = (x, y) => context.getImageData(x, y, 1, 1).data[3];
context.lineWidth = 10; context.lineCap = "square";
context.strokeRect(30, 20, 0, 20);
console.log(alpha(30, 30), alpha(30, 16));
context.lineJoin = "round"; context.strokeRect(30, 20, 0, 20);
console.log(alpha(30, 16));
```

**What browsers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 log `255 0` and `255`: no square cap, and a round join. WebKit 27.2 has the same for the cases `strokeRect without a width` of `tests/profiles/canvas/strokes`. They were run on Dec 31 2026.

**What the transcription does.** The subpath of two points is marked as closed (`ThePathOfTheRectangle` in `spec-data/html/2026-07/canvas-state.notation`). [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The Web Platform Tests of Dec 28 2026 ask for what browsers do: `2d.strokeRect.zero.4` has “strokeRect of Nx0 pixels draws a closed line with no caps”, and `2d.strokeRect.zero.5` “with joins”. Their author [explained in 2011](https://lists.w3.org/Archives/Public/public-html-testsuite/2011Jan/0005.html) that it followed from the text of then, by which the path had all four corners and was closed. The issues of whatwg/html were not searched.
