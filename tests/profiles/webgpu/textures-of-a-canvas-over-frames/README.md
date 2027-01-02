# When the texture of a canvas is another one

`ask.html` asks a canvas for its texture in four frames, one after the other (WebGPU §21.2), and says each time whether it is one that it had before: where the first time is in a script, in a task and in a frame, and for a canvas that is in no document. `chromium-159.0.8154.112.json` and `firefox-162.0.2.json` are the answers of the two on SwiftShader, of Jan 2 2027, without a window.

A texture expires when its canvas is shown, and a browser may do that before the next task too ("Optionally, queue an automatic expiry task"). Chromium does, so each frame has another one. Firefox gives the same texture in all four, also where the canvas is in the document. That is a question of `docs/open-points.md`, where it says what ours does, and no departure: nothing here says whether a page without a window shows its canvas.
