# Plan: WebGL and WebGPU (spec 026)

Lane: gpu, which has spec 067, too. The text first, every unit of it, then the Lean that it asks its host for, then the suites (spec 002 FR18). The units are those of `cargo xtask coverage "WebGL and WebGPU"` on Dec 31 2026.

## Order of work

| | Piece | Serves | Units | State |
|---|---|---|---|---|
| 1 | **WebGPU as data**: the steps of its page, its tables and interfaces, the marks of its other sentences, what it leaves open, and its slips | FR7 to FR13 | 3,014 | written; 53 don't count; a second agent (wasm) reads them |
| 2 | **What its steps ask the host for**: buffers in pages, WGSL's modules as values, texels, draws and dispatches, all of them on `Shaders` | FR8, FR9 | with 1 | `lean/Web/Gpu/`; a page has them with 3 |
| 3 | **The shell and the runner**: a window and a worker with `navigator.gpu`, promises, events, canvases | FR10 to FR12, FR17 | none | waits for HTML's and DOM's programs on `main` |
| 4 | **WebGPU's suite**, 58,770 cases of `src/webgpu/{api,idl,web_platform,compat}`: run whole, repaired, compared with what Chromium and Firefox do | FR17 | none | after 3 |
| 5 | **WebGL 1 and 2 as data**, on OpenGL ES 2.0 and 3.0, which are read and cited only (spec 067 DEC-3) | FR1 to FR4, FR6 | 128 and 129, and 959 paragraphs that nobody has looked at | after WebGPU is through; which sections don't count is written down first (spec 006 DEC-16) |
| 6 | **WebGL's extensions**, with GLSL's and those of ANGLE and OpenGL ES that they name | FR5 | 115 | after 5 |
| 7 | **WebGL's suites** | FR17 | none | after 5 and 6 |
| 8 | **Draw effects, profiles and theorems** | FR14, FR15, FR18 | none | `invalid_executes_nothing` and `mapping_exclusive` after 4, the others after 7 |

## Files

| File | Holds |
|---|---|
| `spec-data/webgpu/<version>/bulk-*.notation` | the steps that every wording of the page means, as the generator writes them |
| `spec-data/webgpu/<version>/{definitions,operations,timelines,shaders,draws,images,attributes}.notation` | what the page says in sentences, and what its words ask for |
| `spec-data/webgpu/<version>/choices.notation` | what the page leaves to the user agent, with what is chosen; the rows are in `docs/open-points.md` |
| `spec-data/webgpu/<version>/corrections.txt` | the steps that are generated otherwise, each with its row in `docs/spec-issues/webgpu-names.md` or `webgpu-rasterization.md` |
| `spec-data/webgpu/<version>/marks.txt` | what each paragraph is: Lean, steps, a choice, or nothing to do |
| `lean/Web/Gen/Webgpu/` | the program that is generated of these |
| `lean/Web/Gpu/Memory.lean` | buffers, in pages of 64 KiB |
| `lean/Web/Gpu/Module.lean` | WGSL's modules and their interfaces as values of a page (`Shaders.Wgsl.ModuleInfo`) |
| `lean/Web/Gpu/{Draw,Texel}.lean` | draws, dispatches and texels, run by `Shaders` on the memory of a page |

## Decisions

- **The device and the queue have no thread of their own.** Their steps run where they are issued, which §3.4.1 allows, and what comes back to the page is a task. The order in which promises settle can be a choice of the caller (FR10).
- **What an adapter can do is data** in `choices.notation`: a profile has its own (FR15).
- **A run never gives a wrong picture instead of none.** What is not built stops as unsupported with its section, and is no error of the page.

## Needed from other lanes

- **check**: HTML's and DOM's programs with the shell, for piece 3.
- **raster-images**: the bitmap of a canvas, for pieces 3 and 5. HTML and WebGPU don't call each other yet, so a canvas with this context works only in the tests of `Web.Gpu.Page`. HTML waits for `IsWebGPUSupported`,
  `FollowTheCanvasRenderingOfWebGPU` and `FollowTheResizingOfWebGPU`, as its `missing.txt` says. Nobody calls `HTMLSpecificationHooks`, `UpdateTheCanvasSize`, `UpdatingTheRenderingOfAWebGPUCanvas` and
  `TransferToImageBitmapFromWebGPU` of WebGPU's §21.3 and §21.4.1, so a canvas that is read has HTML's own bitmap and not what was drawn. Piece 3 ties them together.
