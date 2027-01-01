# The colors of an external texture, multiplied by their alpha or not

**Clause**: WebGPU, the Candidate Recommendation Draft of Nov 16 2026, §6.4.1 Importing External Textures, `importExternalTexture()`.

**What the text says.** “Let _data_ be the result of converting the current image contents of _source_ into the color space _descriptor_.`colorSpace` with unpremultiplied alpha.” So a shader that reads a frame whose pixel has the color 200 and the alpha 128 finds 200.

**The problem.** Nobody does that. Chromium gives a shader the colors multiplied by their alpha, and the conformance suite expects them so. Somebody who blends what such a shader gives, as the text has it, multiplies twice.

**A program**:

```js
const canvas = new OffscreenCanvas(8, 8);
const image = new ImageData(8, 8);
image.data.set([200, 100, 50, 128]);
canvas.getContext("2d").putImageData(image, 0, 0);
const texture = device.importExternalTexture({ source: new VideoFrame(canvas, { timestamp: 0 }) });
// @group(0) @binding(0) var t: texture_external;
// textureLoad(t, vec2(0, 0)) * 255 is (199, 100, 50, 128) by the text, and (100, 50, 25, 128) in Chromium.
```

`getImageData()` gives 199, 100, 50, 128 for this pixel in Chromium and in Firefox, since a canvas keeps its colors multiplied, and so does the frame of it by `copyTo()` in Chromium; in Firefox that is 100, 50, 25, 128.

**What the transcription does.** What the text says: `CurrentImageContentsConvertedTo` in `spec-data/webgpu/20261116/draws.notation` gives colors that are not multiplied, and so does what stands for a device in the runs of `shaders/cts`.

**What others do.** Chromium 159.0.8154.112 was run with WebGPU on SwiftShader's Vulkan on Jan 1 2027. Firefox 162.0.2 has no `importExternalTexture()`. WebKit's build for Linux has no WebGPU, and was not run.

**In the conformance suite.** At commit 0042084b of gpuweb/cts, `createCanvasWithRandomDataAndGetTexels` in `src/webgpu/shader/execution/expression/call/builtin/texture_utils.ts` multiplies the colors that it expects (line 3460), and `src/webgpu/web_platform/external_texture/video.spec.ts` asks for `dstPremultiplied: true` (line 971). 57 cases of `textureSampleBaseClampToEdge` and `textureLoad` read a frame, and none of them passes by the text; with multiplied colors all do.

**Known elsewhere.** Not searched yet.
