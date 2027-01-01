# lean-web

The whole web browser, written to its specifications in Lean, and Node, written to its own source.

JavaScript, the web platform, style, layout and rendering, graphics, media, networking and security, and the whole stack under them, each complete to its specification and checked against Chromium, Firefox and WebKit, and Node against its own release: that is the project ([spec 001](specs/001-architecture/spec.md) DEC-11). On that one semantics you can:

- **model check**: try every order of events and every input within bounds, and get the exact sequence of steps that breaks a rule;
- **prove**: show that a rule holds for every input, every state and every order of events, checked by Lean's kernel;
- **check browsers**: run pages in Chromium, Firefox and WebKit and check what they do, down to pixels, audio samples and network bytes, against what the standards allow ([spec 004](specs/004-testing-and-conformance/spec.md) FR19). The whole stack under the browser (fonts, images, shaders, codecs, protocols) is formalized as sub-projects that stand alone, each in its folder under `subprojects/` ([spec 060](specs/060-sub-projects/spec.md)).

An example of what that allows: *after a click on this button, nothing makes a network request because of that click*, for every state an app can reach. It is a demonstration, and it comes last: first the entire browser and the stack under it are complete in Lean, then the example is proved for a TypeScript app, and then for a React app ([spec 001](specs/001-architecture/spec.md) FR10).

**Status: being built. JavaScript runs (test262 runs on every landing that touches it), pages don't yet.** Work started on Dec 28 2026; milestone M1, the foundations, holds, and the subsystems are being built side by side, one agent each, each to complete before its agent takes another, in bulk within each: JavaScript, WebAssembly, Intl, the web platform, Node, and the sub-projects under the browser ([spec 006](specs/006-milestones-and-lanes/spec.md) DEC-8 to DEC-10). The [specs](specs/README.md) lay out every piece, its requirements and how it is tested. Start with [spec 001](specs/001-architecture/spec.md) and spec 006. To build and check the project from a clone, see [docs/building.md](docs/building.md). What helps it most, and what happens with a pull request: [CONTRIBUTING.md](CONTRIBUTING.md).

## Use it from Lean

lean-web is a Lean package with no dependencies but Lean itself. You need [elan](https://github.com/leanprover/elan), which brings Lean, and nothing else.

**1. Add it to your project,** in your `lakefile.toml`:

```toml
name = "mine"
defaultTargets = ["Mine"]

[[require]]
name = "lean-web"
git = "https://github.com/vjeux/lean-web"
rev = "main"

[[lean_lib]]
name = "Mine"
```

**2. Use the same Lean:** copy the file [lean-toolchain](lean-toolchain) into your project. Lean's own release of the same version works too.

**3. Import what you want,** in `Mine.lean`, and run `lake build`. It gets lean-web and builds the modules that yours needs, which takes seconds for these:

```lean
import Crypto.Hash.Function

#eval (Crypto.Hash.sha256.digest "abc".toUTF8).toList.take 4
-- [186, 120, 22, 191]
```

To try a file without a project, clone this repository, run `lake build Compression` for the library that you want to look at, and then `lake env lean MyFile.lean`. [docs/building.md](docs/building.md) has the rest.

| System | Library | What it does today |
|---|---|---|
| [JavaScript](lean/Ecma/README.md) | `Run`, `Ecma`, `EcmaEngine` | runs scripts and modules, as the standard says or as V8, SpiderMonkey or JavaScriptCore do |
| [Parsing JavaScript](lean/EcmaParse/README.md) | `EcmaParse` | parses scripts, modules and patterns, with proofs about the parser |
| [Intl](lean/Intl/README.md) | `Intl` | the steps of ECMA-402, what it asks of an implementation, and one that answers from Unicode's data for more than nine hundred locales, without the order of strings yet |
| [The web platform](lean/Web/README.md) | `Web` | domains in ASCII; the rest is being built |
| [Compression](subprojects/compression/README.md) | `Compression` | decodes DEFLATE, zlib, gzip, Brotli, Zstandard and GIF's LZW |
| [Unicode](subprojects/unicode/README.md) | `Unicode` | the Character Database, the normalization forms and the case of texts |
| [Cryptography](subprojects/crypto/README.md) | `Crypto` | hashes, MACs, ciphers, signatures, key agreement |
| [Fonts](subprojects/fonts/README.md) | `Fonts` | reads font files and gives the outlines of glyphs |
| [Drawing](subprojects/raster/README.md) | `Raster` | exact coverage of a path, and a canvas as Chromium draws it |
| [Images](subprojects/images/README.md) | `Images` | reads and writes PNG, APNG and JPEG with all of its processes; no other format yet |
| [Node](lean/Node/README.md) | `Node` | Node's own C++ and the C of libuv and HdrHistogram as Lean functions, and Node's own JavaScript on them: small scripts and ES modules run, a minute each, and the language's errors have no message or stack yet. None of Node's own tests passes yet. No cryptography, network, child processes or compression |
| [Network protocols](subprojects/net/README.md) | `Net` | the messages of TLS and DTLS, and the packets and frames of QUIC, HTTP/2, HTTP/3, WebTransport and SCTP, as bytes; the grammars of HTTP's fields, of addresses and of sessions; HTTP/1.1 and HTTP/2 with their fields and the cache, as steps of a client; no keys and no other connection yet |
| [WebAssembly](subprojects/wasm/README.md) | `Wasm` | modules are read from text or bytes, checked and run, with the standard's definitions and arithmetic; what runs is not proved yet but for reading bytes and the arithmetic |
| [Media codecs](subprojects/codecs/README.md) | `Codecs` | decodes AV1, VP9 and VP8, each by a program made of its own specification; no other format yet |
| [PDF](subprojects/pdf/README.md) | `Pdf` | reads and writes PDF files, encrypted ones too; says the color of a page at any point, with its images, transparency and forms, and the text of a document in its order. It draws no whole page yet, and brings no fonts |
| [Shaders](subprojects/shaders/README.md) | `Shaders` | parses and checks WGSL modules and GLSL ES programs, runs compute shaders and render pipelines, and decodes compressed textures |
| [Rust](subprojects/rust/README.md) | `Rust` | both grammars of the language as data, and everything that its texts call undefined behavior, by names; no program runs yet |
| [C and C++](subprojects/c-cpp/README.md) | `IsoC`, `IsoCpp`, `Atomics` | translates programs in C23 and runs them, with its library, threads and atomic operations, on every run that the standard allows, and says by which paragraph one is refused or undefined; nothing of it is proved yet. Of C++23 only the grammar and the lists of what it leaves open, as data |

Media elements have no code yet.

## How it fits together

```
your TypeScript ──► front end (Rust): type stripping, module graph, types, harness
                         │
                         ▼
             ┌──────────────────────────────────────────────┐
  checks ──► │ L4  library models (React …)                 │ ◄── proofs
             │ L2  compiled programs (closures)             │
             │ L1  compiled spec (one Lean function per     │
             │     spec algorithm)                          │
             │ L3  engine data structures                   │
             │ L0  reference semantics: ECMA-262 as data,   │
             │     the machine, web and Node environments   │
             └──────────────────────────────────────────────┘
```

- **L0** is the semantics. Everything else is a faster way to run it, and each layer comes with a theorem that it behaves like L0. A layer without its theorem never runs.
- Everything outside the program is an explicit **choice**: which task runs next, when a timer fires, what the network answers, what the user clicks, what `Date.now()` and `Math.random()` return. A run is its starting state plus its choices, so every counterexample can be replayed.
- Every host **effect** (a request, a storage write, a navigation, output) is logged, and, from milestone M5 on, with the **cause** that led to it, so that "because of the click" becomes something the semantics can state.
- Every upstream (ECMA-262, the web standards, Node, React, TypeScript, the bundler) is a **version** chosen by a version set. Each defaults to its latest published version; other versions are added beside it as data and swapped by name.

## The specs

- Cross-cutting: [001 architecture](specs/001-architecture/spec.md), [002 project rules](specs/002-project-rules/spec.md), [003 repository and tooling](specs/003-repository-and-tooling/spec.md), [004 testing and conformance](specs/004-testing-and-conformance/spec.md), [005 trust and soundness](specs/005-trust-and-soundness/spec.md), [006 milestones and lanes](specs/006-milestones-and-lanes/spec.md), [007 cycle and releases](specs/007-cycle-and-releases/spec.md)
- JavaScript (L0): [010 ECMA-262 as data](specs/010-ecma262-as-data/spec.md), [011 machine and model](specs/011-machine-and-model/spec.md), [012 numbers, strings and implementation choices](specs/012-numbers-strings-and-implementation-choices/spec.md), [013 built-ins](specs/013-built-ins/spec.md), [014 host interface, choices, causes and effects](specs/014-host-choices-causes-effects/spec.md), [015 parsing and early errors](specs/015-parsing-and-early-errors/spec.md), [016 WebAssembly](subprojects/wasm/specs/016-webassembly/spec.md), [017 Intl](specs/017-ecma402-intl/spec.md)
- The browser: [020 web platform](specs/020-web-platform/spec.md), [022 CSS, style and layout](specs/022-css-style-layout/spec.md), [023 canvas, SVG and frames](specs/023-canvas-svg-and-frames/spec.md), [024 workers, storage and devices](specs/024-workers-storage-devices/spec.md), [026 WebGL and WebGPU](specs/026-webgl-and-webgpu/spec.md), [027 media and audio](specs/027-media-and-audio/spec.md), [029 security policies](specs/029-security-policies/spec.md)
- Node: [021 Node](specs/021-node/spec.md)
- The stack under them, as sub-projects ([060](specs/060-sub-projects/spec.md)): [061 Unicode](subprojects/unicode/specs/061-unicode/spec.md), [062 compression](subprojects/compression/specs/062-compression/spec.md), [063 cryptography](subprojects/crypto/specs/063-cryptography/spec.md), [064 fonts](subprojects/fonts/specs/064-fonts/spec.md), [065 raster and color](subprojects/raster/specs/065-raster-and-color/spec.md), [066 images](subprojects/images/specs/066-images/spec.md), [067 shaders and GPU](subprojects/shaders/specs/067-shaders-and-gpu/spec.md), [068 media codecs](subprojects/codecs/specs/068-media-codecs/spec.md), [069 network protocols](subprojects/net/specs/069-network-protocols/spec.md), [070 PDF](subprojects/pdf/specs/070-pdf/spec.md), [073 Rust](subprojects/rust/specs/073-rust/spec.md)
- Speed layers: [030 compiled spec](specs/030-compiled-spec/spec.md), [031 compiled programs](specs/031-compiled-programs/spec.md), [032 engine data structures](specs/032-engine-data-structures/spec.md), [033 library models](specs/033-library-models/spec.md)
- Front end and user surface: [040 TypeScript front end](specs/040-typescript-front-end/spec.md), [041 properties, harnesses and reports](specs/041-properties-harnesses-reports/spec.md)
- Checking and proving: [050 model checker](specs/050-model-checker/spec.md), [051 program logic and proof automation](specs/051-program-logic/spec.md), [052 effect analysis](specs/052-effect-analysis/spec.md), [053 React](specs/053-react/spec.md)

Related work and what this project takes from it: [docs/prior-art.md](docs/prior-art.md).

## License

MIT, except `spec-data/` and `inputs/`: text copied from the standards keeps each standard's own copyright notice and license, which sit beside it in `spec-data/<standard>/<version>/LICENSE.md`. Sentences of a standard that comments quote, in quotation marks and with the section that they are from, are under those notices too. The few Lean files that are ported from an engine or a library say so at their head and keep its license, which is in `spec-data/<implementation>/<version>/LICENSE.md`. `inputs/` has the RFC Editor's errata, as they are, and a `LICENSE.md` beside them says whose they are.
