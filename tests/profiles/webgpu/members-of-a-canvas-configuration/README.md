# What a browser takes of the configuration of a canvas, and gives of it

`ask.html` configures a canvas for WebGPU (§21.4) with members that say whether somebody asks for them, and then asks `getConfiguration()` what it has. `chromium-159.0.8154.112.json` and `firefox-162.0.2.json` are the answers of the two, on SwiftShader, of Jan 2 2027.

Firefox asks neither for `colorSpace` nor for `toneMapping`, takes a `mode` that is none, and gives neither member back. The row `webgpu/members-of-a-canvas-configuration` of `docs/disagreements.md` rests on this.
