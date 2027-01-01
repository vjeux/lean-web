# Plan: shading languages and GPU pipelines

Lane: shaders. Each piece names the requirements that it serves, and is handed over with the counts of `cargo xtask coverage Shaders`.

## Order of work

By the texts and their forms, the form with the most units first (spec 006 DEC-9): what a text says formally is read, printed back and generated before anything is written by hand. The units and paragraphs are what `coverage` counts on Dec 30 2026.

| | Piece | Serves | Units | State |
|---|---|---|---|---|
| 1 | **WGSL's formal parts**: 124 rules of its grammar, 172 keywords and reserved words, 365 tables and 14 declarations with every type rule, built-in function, format, layout, attribute, built-in value and accuracy; the parser that §3.1 asks for | FR1, FR3 | 365 tables, 208 definitions, 15 pieces of code | read and generated; 478 cells of the tables are prose |
| 2 | **WGSL's types**: the syntax tree of §5 to §13, scopes, the type rules with conversions and overload resolution, const- and override-expressions, layouts | FR1 | with 3 and 4: 435 definitions, 227 sentences, 20 algorithms and 2,360 paragraphs | the syntax tree is there, the values with all operators and numeric functions, and the rules with layouts and overload resolution |
| 3 | **WGSL's analyses**: behaviors, uniformity with its diagnostics, aliases, the interfaces of entry points, limits | FR1, FR12 | | |
| 4 | **WGSL's execution**: expressions, statements, memory and its model, the built-in functions, and §15.7's accuracy as sets | FR2, FR16 | | |
| 5 | **GLSL ES 1.00 and 3.00**: a front end for both, whose programs are in the types and the commands that WGSL's run in (`Shaders.Glsl`), and the draw of OpenGL ES on the renderer of WebGPU (`Shaders.Render.Gl`) | FR4 | `khronos-gles` has no units: nobody else may print its words, so it was read and written section by section | the preprocessor, the grammar, all checks, linking, running; of the extensions only those that add functions, outputs or a depth |
| 6 | **Formats**: the Data Format Specification's, WebGPU §26 and OpenGL ES's, the compressed ones among them | FR8 | the first of these is not pinned yet | |
| 7 | **The pipelines** from the formulas of OpenGL ES and WebGPU §23: vertices, clipping, rasterization, sampling, blending, readbacks | FR5 to FR7, FR9, FR10 | 1,340 of `webgpu`, with spec 026 | |
| 8 | **The APIs** of WebGPU and WebGL, with the reader of steps in prose that the web's other standards have | spec 026 | 125 and 128 of WebGL's | |
| 9 | **Suites and profiles**: Khronos's and WebGPU's conformance tests, and the browsers | FR11, FR13, FR15 | not pinned yet | |

Pieces 2 to 4 share their paragraphs. Each is quoted above the Lean that does what it says, or has a mark in `spec-data/wgsl/<version>/marks.txt`, and counts when a second agent has read it with that (DEC-6). `wgsl-gen units` prints them: with `--open` those that nothing is tied to, with `--unread` those that wait for the second agent, and for named ones all that is to be read.

## How WGSL is read

- `wgsl-gen` (`crates/wgsl-gen`) reads the pinned page as it is published. What it reads it prints again, and the two have to be the same but for white space. It stops at everything that it does not know.
- **The grammar** (§1.2) becomes data in Lean: tokens with their patterns, and productions. The generator makes the LALR(1) states of it, and a conflict stops it. The program that runs them is written once and proved once, for any table: what it gives is a tree of the grammar (`parse_derives`), whose leaves are the text (`parse_reads`).
- **The tables** are read with `spec-data/wgsl/<version>/phrasebook.txt`: words with holes, and beside them their meaning in Lean. A cell is read whole and in exactly one way: one that no phrase reads, that two read, or a phrase that the text does not use, is an error. A column of prose is named as such in the phrasebook, and each of its cells counts as open.
- **The lists of names** (§3.8, §13.3.1.1, §16) are the enumerations.

## Decisions

- **One phrasebook, and no parser for each kind of table.** The 365 tables have 40 forms, and most cells are phrases that come back in other tables. DEC-5.
- **The scanner looks for a token in the state of the parser that asks for it**, as §3.1 says. Of two tokens of the same length a word comes before a pattern, and a swizzle name is read as an identifier; the type of what stands before the point says which of the two it is.
- **Proved for any table, not for this one.** That the parser accepts every module of the grammar, and that its number of steps is enough, is not proved yet. Nor is that the scanner gives the longest of all tokens that the state allows: it is proved of those that begin with the next character, and that no other one can match is not. A validator for the states would show both, and that no module has two trees.
- **Unicode 14.0.0** for identifiers, which §3.7 names, as an input of its own.
- **GLSL ES has no interpreter of its own.** Its expressions become terms of WGSL's tree and its statements the commands there, for the values, the operators and the accuracy of `highp` are the same but where the text of GLSL ES says otherwise. What it has beside them has names that begin with `glsl:`. What an expression does besides its value goes in front of it as commands, in the order of §5.9. A browser on a desktop computes `mediump` and `lowp` as `highp`, and so does this one; `isFull := false` gives each its own range.

## Needed from other lanes

- **check**: the reader of steps in prose, for piece 8.
- **raster-images**: transfer functions and color spaces, for external textures and canvases.
- **wasm**: rounding, for the values that literals and const-expressions have.
