# `transferToImageBitmap` of a canvas without pixels

**Section**: HTML (Review Draft of July 2026) §4.12.5.3 The `OffscreenCanvas` interface, `transferToImageBitmap`, step 3.

**What the text says.** After the canvas was asked whether it is detached and whether it has a context, step 3 makes the image: “Let _image_ be a newly created `ImageBitmap` object that references the same underlying bitmap data as this `OffscreenCanvas` object's bitmap.”

**The problem.** Nothing is said of a canvas whose width or height is 0. By the text the result is an `ImageBitmap` without a width, which no other way makes: `createImageBitmap` rejects its promise for a source without pixels (§8.11).

**A program.**

```js
for (const [width, height] of [[0, 1], [1, 0], [0, 0]]) {
  const canvas = new OffscreenCanvas(width, height);
  canvas.getContext("2d");
  try { console.log(canvas.transferToImageBitmap().width); } catch (error) { console.log(error.name); }
}
```

**What browsers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 log `UnknownError` three times, and do the same with the contexts `bitmaprenderer` and `webgpu`. They were run on Dec 31 2026.

**What the transcription does.** The generated steps throw an "UnknownError" `DOMException` where the bitmap has no pixels (`spec-data/html/2026-07/corrections.txt`, `canvas-transfer-without-pixels`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it. WebGPU's conformance suite asks for an exception, and leaves open which (`web_platform/canvas/readbackFromWebGPUCanvas.spec.ts`).

**Known elsewhere.** Not searched yet.
