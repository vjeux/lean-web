# Specs

A spec records a contract lean-web keeps, and the tests that hold it to that contract. It is how a requirement survives refactors, rewrites and new contributors: if a change breaks a requirement, a test cited by the spec fails, and the change does not land.

Each spec has numbered requirements (in RFC 2119 terms), a verification plan naming the tests that hold them, and a decision log. Specs start as **Drafts** whose Verification cells say what test or check is to be built (`TODO …`), and become Active as those tests exist.

## Layout

```
specs/
  README.md              this file
  TEMPLATE.md            copy it to start a spec
  001-architecture/spec.md
  002-project-rules/spec.md
  ...
```

- One directory per spec, `NNN-slug/`, holding `spec.md` and, while it is being built, an optional `plan.md` written by the lane that builds it.
- Numbers are 3 digits, assigned in order within their range and never reused.
- Number ranges by area:
  - 001–009 cross-cutting (coordinator)
  - 010–019 JavaScript reference semantics (L0)
  - 020–029 environments: web platform, Node
  - 030–039 speed layers (L1–L4)
  - 040–049 front end and user surface, and how other programs drive a browser
  - 050–059 checking and proving
  - 060–079 the sub-projects under the browser and Node

## The specs today

- [001 architecture](001-architecture/spec.md): the layers, the one-semantics rule, choices, causes and effects.
- [002 project rules](002-project-rules/spec.md): how everyone works.
- [003 repository and tooling](003-repository-and-tooling/spec.md): layout, Lean and Rust, `cargo xtask`, pinned upstreams.
- [004 testing and conformance](004-testing-and-conformance/spec.md): test262, WPT, Node's tests, differential testing, gates.
- [005 trust and soundness](005-trust-and-soundness/spec.md): what is trusted, axioms, assumptions.
- [006 milestones and lanes](006-milestones-and-lanes/spec.md): the order of work and how agents split it.
- [007 the cycle and releases](007-cycle-and-releases/spec.md): when the cycle runs, who reads it, and how releases are cut, numbered, checked and published.
- [010 ECMA-262 as data](010-ecma262-as-data/spec.md): the spec transcribed, checked against its text, compiled to Lean.
- [011 machine and model](011-machine-and-model/spec.md): the step machine, the abstract model and its laws, the concrete model.
- [012 numbers, strings and implementation choices](012-numbers-strings-and-implementation-choices/spec.md): binary64, UTF-16, BigInt, implementation-defined behavior.
- [013 built-ins](013-built-ins/spec.md): the standard library, clause by clause.
- [014 host interface, choices, causes and effects](014-host-choices-causes-effects/spec.md): the seam every environment plugs into.
- [015 parsing and early errors](015-parsing-and-early-errors/spec.md): the parser the semantics owns.
- [016 WebAssembly](../subprojects/wasm/specs/016-webassembly/spec.md): the core language from its formal source, its JavaScript and Web APIs.
- [017 ECMA-402 (Intl)](017-ecma402-intl/spec.md): Intl with CLDR's data, per engine profile.
- [020 web platform](020-web-platform/spec.md): DOM, events, the HTML event loop, timers, Fetch, URL, Encoding, storage; the core of the browser.
- [022 CSS, style, layout and rendering](022-css-style-layout/spec.md): the cascade, layout, fonts, frames, jank and visual stability.
- [023 canvas, images, SVG and frames](023-canvas-svg-and-frames/spec.md): the 2D APIs, SVG, and the pixels of each frame.
- [024 workers, storage, networking and device APIs](024-workers-storage-devices/spec.md): everything else a browser exposes, with an inventory of every interface.
- [026 WebGL and WebGPU](026-webgl-and-webgpu/spec.md): the GPU APIs, over spec 067.
- [027 media elements and Web Audio](027-media-and-audio/spec.md): media, Web Audio's samples and WebRTC's media, over spec 068.
- [029 security and privacy policies](029-security-policies/spec.md): CSP, permissions, cross-origin policies, partitions.
- [021 Node](021-node/spec.md): modules, the Node event loop, process, fs, net and http as effects.
- [030 compiled spec](030-compiled-spec/spec.md): L1.
- [031 compiled programs](031-compiled-programs/spec.md): L2.
- [032 engine data structures](032-engine-data-structures/spec.md): L3.
- [033 library models](033-library-models/spec.md): L4.
- [040 TypeScript front end](040-typescript-front-end/spec.md): from a TypeScript project to the semantics' input.
- [041 properties, harnesses and reports](041-properties-harnesses-reports/spec.md): how users state rules and read results.
- [050 model checker](050-model-checker/spec.md): exploring runs.
- [051 program logic and proof automation](051-program-logic/spec.md): proving things about programs.
- [052 effect analysis](052-effect-analysis/spec.md): which effects code can reach, proved sound.
- [053 React](053-react/spec.md): React on the semantics, its model, the facts proofs rely on.
- [060 sub-projects](060-sub-projects/spec.md): how the whole stack is split into sub-projects, a folder each under `subprojects/`, that stand alone. Their specs move into their folders; this list stays the index of every spec.
- [061 Unicode and text algorithms](../subprojects/unicode/specs/061-unicode/spec.md): the Character Database, normalization, bidi, breaks, collation.
- [062 compression formats](../subprojects/compression/specs/062-compression/spec.md): DEFLATE, zlib, gzip, Brotli, Zstandard, LZW.
- [063 cryptography](../subprojects/crypto/specs/063-cryptography/spec.md): hashes, ciphers, signatures, certificates.
- [064 fonts, shaping and glyph rasterization](../subprojects/fonts/specs/064-fonts/spec.md): font files, TrueType hinting, OpenType shaping, glyphs to pixels.
- [065 2D rasterization, compositing and color](../subprojects/raster/specs/065-raster-and-color/spec.md): paths to pixels, blending, filters, color spaces.
- [066 image formats](../subprojects/images/specs/066-images/spec.md): PNG, GIF, JPEG, WebP, AVIF, JPEG XL and the rest, decoded exactly.
- [067 shading languages and GPU pipelines](../subprojects/shaders/specs/067-shaders-and-gpu/spec.md): GLSL ES, WGSL and what a GPU may compute.
- [068 media codecs and containers](../subprojects/codecs/specs/068-media-codecs/spec.md): AV1, VP9, VP8, Opus, FLAC and the others.
- [069 network protocols](../subprojects/net/specs/069-network-protocols/spec.md): HTTP/1.1, 2 and 3, QUIC, TLS, DNS, WebSocket, WebRTC's transports, cookies.
- [070 PDF](../subprojects/pdf/specs/070-pdf/spec.md): PDF as browsers' viewers read and draw it, with the decoders PDF adds.
- [072 C and C++](../subprojects/c-cpp/specs/072-c-and-cpp/spec.md): both languages with both libraries, and what their texts leave open.
- [073 Rust](../subprojects/rust/specs/073-rust/spec.md): the language whole, from the Rust Reference and the FLS, and its library from its source.

## A spec

Every `spec.md` starts with one header line:

```
**ID**: `NNN-slug` · **Created**: YYYY-MM-DD · **Status**: Draft | Active · **Decider**: vjeux · **Owner**: <lane> · **Builds on**: spec NNN, …
```

Then these sections, in this order:

1. **Intent**: what the spec is for and what changes for a user, in plain words.
2. **Terms** (optional): words the requirements use in a precise sense.
3. **Requirements**: one bullet per requirement, `- **FR<n> — <title>.** <text>`, using the RFC 2119 keywords (MUST, MUST NOT, SHOULD, MAY) in capitals. Each requirement is one testable promise. A requirement checked by reading is marked *(review)*.
4. **Verification plan**: a table, `| Req | Verification | Level |`, with one row per requirement, or one for each of its tests behind each other, in the order of their names. What several lanes add tests to has one for each, so that no two of them change the same line; `cargo xtask spec-check --lines "004 FR10"` cuts a row so.
5. **Decision log**: `### DEC-<n> — <title>`, each giving the decision, why, the alternatives rejected, and the date. A decision vjeux made or accepted says so, quoting him where he wrote it (he accepted the plan's first proposed decisions on Dec 28 2026: "okay that looks good"). A design decision the coordinator made says "Coordinator's decision": vjeux delegated design (Dec 28 2026: "you design the plan, why do you ask me!?"), and he can change any decision.
6. **Open questions** (optional): `- **OQ<n> — <question>.**`

## Verification entries

Each entry in a Verification cell is in backticks:

| Entry | Meaning |
|---|---|
| `` `name_of_test` `` | a Rust `#[test]`, a Lean `theorem`, or a Lean `def` that a `#guard` or a `run_meta` runs, of that name |
| `` `xtask <command>` `` | a `cargo xtask` subcommand |
| `` `suite <name>` `` | a conformance suite or a slice of one (`suite test262/built-ins/Array`) |
| `` `theorem <Name>` `` | a Lean theorem that `cargo xtask axioms` checks, by its whole name |
| `` `review: <what>` `` or `` `review` `` | a manual check; it may stand beside other entries, and stands alone only for a requirement marked *(review)* |
| `` `TODO <what>` ``, or `` `TODO` `` and then what | to be built, or not run yet; allowed only in a Draft spec |

Entries are separated by `;` or `,`, and an entry may have words before it. What is in parentheses, or follows an entry without a separator, explains it. Whatever a cell names without `TODO` is there, in a Draft spec too: an entry, and a theorem, a suite or a command in an explanation (spec 005 FR14).

A name in Lean is whole, `Crypto.Gcm.decrypt_encrypt`, and is that of one test or theorem only: `cargo xtask spec-check --whole-names` writes those that are only the end of one. The comment of a test, and of a theorem, starts with the requirement it is listed for. A `#guard` has no name of its own, so what it runs is a definition:

```lean
/-- spec 012 FR4: the shortest digits that read back as the same number. -/
def number_to_string_edges : Bool := …
#guard number_to_string_edges
```

The level column says what kind of evidence it is: unit, integration, conformance (test262, WPT, Node's tests), differential (against real engines), proof, or review.

## Rules

- **Decisions are recorded here.** Specs are the source of truth. A decision vjeux makes or agrees to, in any conversation, is recorded in the relevant spec, as a requirement change or a DEC entry quoting it with the date, and committed before anyone is told to act on it. A new spec is added when none fits. Notes and chat are not authoritative: where they disagree with a spec, the spec wins.
- **Current state only.** A spec says what holds now. A changed requirement is edited in place; one that no longer applies is deleted. Git keeps the history.
- **Numbers don't move.** Tests cite requirement numbers, so a requirement keeps its number while it exists, and a new one takes the next number after the highest the spec has used.
- **Tests cite what they protect.** A test that exists because of a requirement says so in its doc comment: `/-- spec 012 FR4: ... -/` in Lean, `/// spec 040 FR3: ...` in Rust.
- **Every regression gets a requirement and a test.** A bug fix lands with a test cited from a spec's Verification plan, adding a requirement when none covers it.
- **Status.** A **Draft** spec may have `TODO` in its Verification cells. An **Active** spec may not: every requirement has at least one entry that resolves.
- **Changing a spec** is a decision: vjeux decides, and the change is recorded as above.

## The check

`cargo xtask spec-check` (spec 003 FR6) fails the build when a spec's directory, header, sections, requirements, verification plan or decisions are not as described above; a requirement has none of the keywords in capitals; numbers repeat; an owner is not a lane of spec 006; this file does not list a spec; a Verification cell names something that is not there and does not say `TODO`, or by a name that is not whole or fits several, or a test or a theorem whose comment does not start with the requirement, or says `TODO` of one that is there and does (spec 005 FR14); an Active spec has a requirement without a resolving Verification entry, or a `TODO`; a test protects a spec that has no `plan.md` yet (spec 006 FR3; the coordinator's specs are exempt); or anything in the repository cites a spec, requirement or decision that does not exist. `--coverage` prints how each requirement stands.
