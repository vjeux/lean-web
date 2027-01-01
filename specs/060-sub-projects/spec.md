**ID**: `060-sub-projects` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: coordinator · **Builds on**: spec 001, spec 003, spec 006

# Sub-projects

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

The whole stack a browser runs, formalized in Lean so that browsers can be checked against it (spec 001 DEC-8), is too large to build as one undivided project. It is split into sub-projects, each in a folder of its own in this one repository (DEC-1). The parts that do not depend on JavaScript (Unicode, compression, cryptography, fonts, 2D rendering, images, shading languages and GPU pipelines, media codecs, network protocols, WebAssembly's core language) are the sub-projects, in `subprojects/<name>/`; the main project at the root (the JavaScript semantics, the Node and browser environments, and checking and proving) binds them. Each sub-project has its own specs, suites, expectations, lanes and landing checks in its folder, so it can be built, checked and used alone, by this project or by anyone.

## Terms

- **Sub-project**: a folder `subprojects/<name>/` that holds one part of the stack: its specs, its Lean libraries, its data, its suites and expectations; and the lanes that own it.
- **Main project**: the root of the repository: the JavaScript semantics, Intl, the Node and browser environments, the layers, and checking and proving.
- **Standalone**: importing no library of the JavaScript semantics (`Ecma`, `EcmaEngine`, `EcmaParse`, `Host`), of Intl, or of the environments (`Web`, `Node`). Every sub-project is standalone.
- **Binding**: the part of an environment that exposes a standalone sub-project to JavaScript, for example `lean/Web/Graphics/` over `Raster` and `Images`.

## Requirements

- **FR1 — The sub-projects, a folder each.** The repository MUST hold these sub-projects, each in its folder with its libraries, its specs and its lanes in spec 006:
  - `subprojects/unicode/`: `Unicode` (spec 061).
  - `subprojects/compression/`: `Compression` (spec 062).
  - `subprojects/crypto/`: `Crypto` (spec 063).
  - `subprojects/fonts/`: `Fonts` (spec 064).
  - `subprojects/raster/`: `Raster` (spec 065).
  - `subprojects/images/`: `Images`, and `Heif`, which is made from texts that are sold (spec 066).
  - `subprojects/shaders/`: `Shaders` (spec 067).
  - `subprojects/codecs/`: `Codecs`, and `Mp4`, which is made from such a text (spec 068).
  - `subprojects/net/`: `Net` (spec 069).
  - `subprojects/wasm/`: `Wasm`, WebAssembly's core language (spec 016); its JavaScript and Web APIs are bindings of the main project.
  - `subprojects/pdf/`: `Pdf`, PDF as browsers' viewers show it (spec 070), by vjeux's decision (DEC-6).
  - `subprojects/sqlite/`: `Sqlite`, SQLite for Node's `node:sqlite`, by vjeux's decision (DEC-7); the folder comes with its spec, number 071, which its agent writes first.
  - `subprojects/c-cpp/`: C and C++, both languages with both libraries, by vjeux's decision (DEC-8); the folder and the names of its libraries come with its spec, number 072, which its agent writes first.
  - `subprojects/rust/`: Rust, the language with its library, by vjeux's decision (DEC-9); the folder and the names of its libraries come with its spec, number 073, which its agent writes first.

  Each folder MUST hold: `README.md` (what the sub-project is, how it is used from Lean (spec 003 FR19), and how to build and check it alone); `specs/` (its specs, numbered in the one series that `specs/README.md` indexes); `lean/<Lib>/` (its libraries, declared in the root `lakefile.toml` with that source directory); `spec-data/` (its transcriptions and data, each version with its `LICENSE.md`, spec 003 FR14); `tests/` (its own cases and its expectations); and `crates/` when it has Rust tools (members of the root workspace). Nothing of a sub-project MAY be outside its folder. The main project stays at the root: `lean/`, `specs/`, `spec-data/`, `tests/` and `crates/` there are its own and the shared tools'.
- **FR2 — Standalone means no JavaScript.** A standalone sub-project MUST import only Lean's own library (spec 003 FR4), the standalone sub-projects listed for it in spec 003 FR2, and the notation's Lean types (spec 010 FR1), which move from `Ecma` to a library of their own, `Notation`, when the first standalone sub-project transcribes a standard. `cargo xtask deps` MUST refuse any other import.
- **FR3 — Each sub-project checks alone.** The shared tools (`cargo xtask spec-check`, `deps`, `gen`, `axioms`, `replay`, `spec-data --check`, the gates) MUST find every sub-project's specs, modules, data and expectations in its folder. Each sub-project MUST have its own entries in the landing map (spec 004 FR10), its own suites and expectations files (`subprojects/<name>/tests/expectations/<suite>/`), and `cargo xtask full-check --cycle --sub-project <name>` MUST run its whole cycle alone. A suite or a comparison that needs more than one sub-project may import MUST be one of a crate of the main project (`crates/`), and is found in the same way. A landing MUST run the checks of the sub-projects its files touch and of those that import them, and no others.
- **FR4 — Self-contained.** *(review)* A sub-project's folder MUST NOT depend on a file outside it other than the shared tools (`xtask`, `crates/notation`, `crates/versions`, and the notation's Lean types once they are the library `Notation`, FR2), and the main project MUST reach it only through its libraries' modules.
- **FR5 — One cap, one queue.** *(review)* All sub-projects together MUST stay within spec 006 FR4's cap of agents and land through the coordinator (spec 006 FR10). A sub-project is not a project of its own for the cap unless vjeux says so.
- **FR6 — One profile through every sub-project.** Where a sub-project models what a standard leaves to the implementation, it MUST take the engine or browser profile (spec 012 FR8, spec 001 FR13) as a parameter, so that an environment passes one profile through every sub-project it binds.
- **FR7 — Comparisons by sub-project.** A sub-project's comparisons with other implementations MUST be named `cargo xtask differential <sub-project>/<engine>` (for example `raster/chromium`, `fonts/chromium`, `codecs/firefox`, `unicode/node`, `compression/node`, `wasm/node`), declared by the metadata of its crates (spec 003's `package.metadata.comparisons`), so that a sub-project adds a comparison without a change to `xtask`; a difference that a comparison finds MUST have its case in `tests/profiles/<text>/` and its entry in `docs/disagreements.md` in the same commit (spec 004 FR20, FR26); only the main project's parts stay options of an engine (`--numbers`, `--parse`, `--regexp`, `--env`, `--intl`, `--layout`, `--audio`, `--media`, `--policies`).
- **FR8 — Runners apart from libraries.** A sub-project's runner executables (the programs that its suites and comparisons drive) MUST be modules `<Lib>.Run.*` beside its library, importing `Protocol` (spec 003 FR2), which nothing else imports; its library MUST NOT import `Protocol` or any runner.
- **FR9 — The import graph.** Which sub-projects a sub-project imports MUST be exactly spec 003 FR2's list, changed only with the spec that needs it: `Fonts` imports `Unicode`, `Compression` and `Raster` (WOFF 2's Brotli, outlines); `Images` imports `Compression`, `Raster` and `Codecs` (PNG's DEFLATE, lossy WebP's VP8, AVIF's AV1); `Codecs` imports `Raster`, `Compression` and `Crypto` (Matroska's `ContentCompression`, and the MD5 of its samples that a FLAC stream has, spec 068 FR2, FR10); `Shaders` imports `Raster`; `Net` imports `Compression` and `Crypto`; `Pdf` imports `Unicode`, `Compression`, `Crypto`, `Fonts`, `Raster` and `Images` (text, FlateDecode and LZWDecode, the security handlers, embedded fonts, drawing, DCTDecode); the others import none.
- **FR10 — A new sub-project needs vjeux's word.** *(review)* The list of FR1 MUST change only by vjeux's decision, recorded here with his words: a part of the stack that has no sub-project yet stays outside, through choices and effects, until vjeux decides.
- **FR11 — Every sub-project whole, in bulk.** *(review)* Each sub-project MUST take the whole of its pinned texts at once (spec 002 FR18, spec 006 DEC-8): what a text gives as data (OpenType's tables and structures, a codec's syntax tables, Unicode's data files, a protocol's frame layouts, the ASN.1 modules of certificates, a format's chunk types) MUST be read and generated from the text in bulk wherever its structure allows, and what it gives as algorithms MUST be covered algorithm by algorithm across the whole text, never only what one file, image, font or test needs. Its counts are spec 004 FR25's, and a sub-project's milestone ends when they are complete.
- **FR12 — From the text, never matched after.** *(review)* A sub-project's Lean MUST come from its texts unit by unit (spec 004 FR25), those that `external.toml` marks "only to read" included, their quotations under `spec-data/` with their notice (DEC-5): what a text gives formally (pseudocode such as FIPS 203's algorithms, tables of fields and structures, grammars, ASN.1 modules, code lists) MUST be read by a reader with a round trip and generated, as ECMA-262 is (spec 010), without any of its words where these are not to be in the repository (spec 003 FR14); only what a text says in plain prose MAY be written by hand, and then from its unit, with the sentence it does quoted beside it, or for such a text its section cited. Lean written before its unit was read MUST be checked against the unit and changed where it differs from the text, never the reading of the unit fitted to the code (DEC-4).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `sub_projects_have_their_folders` (each folder of the list has its README.md, specs/ and lean/), `files_outside_the_folders_are_refused`, `modules_outside_the_layout_are_refused` (each library is declared with its source directory there); `review: the list against the repository, each milestone` | unit, review |
| FR2 | `xtask deps` (no standalone sub-project imports a library of JavaScript or of an environment); `imports_outside_the_graph_are_refused` | integration, unit |
| FR3 | `tools_find_sub_projects` (a spec, data and expectations in a sub-project's folder are each found), `modules_are_listed_after_they_are_written` (a module); `landing_map_covers_each_sub_project`, `landing_plan_follows_the_map`, `changes_reach_what_imports_them`; `xtask full-check --cycle --sub-project unicode`, `the_cycle_of_a_sub_project_is_its_own`, `a_sub_project_has_its_own_crates`; `own_suites_are_found`, `the_main_project_has_suites_of_its_crates`, `a_suite_that_nobody_has_built_reads_nothing`, `a_change_runs_the_suites_it_reaches`, `what_a_suite_names_is_there`, `a_suite_gets_the_version_of_the_profiles_too`, `a_suite_has_the_versions_of_the_profiles_too`, `cases_are_driven_as_every_suite`, `a_case_can_ask_again`, `every_case_has_a_name_and_a_place`, `cases_have_no_modes` (a suite of a sub-project); `own_comparisons_are_found`, `what_a_comparison_names_is_there`, `old_finds_are_gone` (a comparison of a sub-project) | unit, integration |
| FR4 | `review: a sub-project builds and checks with only its folder and the shared tools`; `generators_exist_and_their_files_are_committed` (its generators write in its folder) | review, unit |
| FR5 | `review` | review |
| FR6 | `TODO profile_reaches_every_binding` | unit |
| FR7 | `own_comparisons_are_found`, `what_a_comparison_names_is_there` (each `differential <sub-project>/<engine>` found from crate metadata) | unit |
| FR8 | `xtask deps` (no library imports `Protocol` or a runner) | integration |
| FR9 | `xtask deps` (the import graph of spec 003 FR2); `sub_projects_import_what_the_spec_lists` | integration, unit |
| FR10 | `review: the list of FR1 changes only with vjeux's words in this spec` | review |
| FR11 | `TODO xtask coverage` (spec 004 FR25) for each sub-project; `review: each sub-project's plan generates what its texts give as data and orders the rest by units unlocked` | integration, review |
| FR12 | `review: each hand-off's Lean comes from its units, generated where the text is formal and quoted sentence by sentence where it is prose`; `TODO units_quote_their_sentences` (spec 004 FR25) | review, integration |

## Decision log

### DEC-1 — A folder each, one repository

vjeux, Dec 28 2026, 11:48 Paris, on the plan for the whole stack: "You may want to split into sub projects". Asked whether they should be repositories of their own, vjeux, Dec 28 2026, 12:12 Paris: "Different folders, same repo." The split follows the standards: everything that does not need JavaScript is a sub-project, so that a TrueType rasterizer, a PNG decoder or the semantics of GLSL can be built, checked and used alone, and each lives under `subprojects/` with everything that is its own. The notation's tools, the landing checks, the version sets and the landing queue are shared, and a change across sub-projects lands as one commit.

### DEC-2 — The main project stays at the root

The JavaScript semantics, the environments and checking bind every sub-project, and five lanes work in them; moving them into a folder of their own would rename every path those lanes use and gain a reader nothing. Coordinator's decision, Dec 28 2026.

### DEC-3 — Exhaustive: comparisons, runners, the graph, and new sub-projects

vjeux, Dec 28 2026, 13:08 Paris: "Please make sure that all the specs you are writing are complete and comprehensive. I don't want any shortcuts. Be exhaustive and take all the time you need." This spec now says how a sub-project names its comparisons (the tooling lane's proposal of Dec 28, accepted), where its runners live, which sub-projects import which (`Codecs` now imports `Compression` for Matroska's `ContentCompression`, spec 068 FR2), and that a new sub-project needs vjeux's word. Coordinator's decision, Dec 28 2026.

### DEC-4 — From the spec, not matched to the code

vjeux, Dec 29 2026, 13:12 Paris, when the sub-projects' hand-written libraries were to be tied to their texts' units after the fact: "Isn't it backwards? Shouldn't we be building things from the spec instead of doing the implementation to try and match the codebase?" So every sub-project's Lean comes from its texts unit by unit: what a text gives formally is generated by a reader with a round trip, what it says in prose is written from its unit with the sentence quoted, and Lean written earlier is checked against each unit and changed where it differs (FR12). Decided by vjeux, Dec 29 2026.

### DEC-5 — The texts marked "only to read" are used, with their notice

vjeux, Dec 29 2026, asked whether anything derived from the seven texts that `external.toml` marks "only to read" may be committed (OpenType's pages; Adobe's notes #5176 and #5177 on CFF; Adobe's PostScript Language Reference; WebM Encryption; the papers on RIPEMD-160, BLAKE2 and SipHash), the question of 16:07 naming VP9's specification by mistake and the right list being before him at 16:15: at 16:07 Paris, "This is non commercial"; at 16:08, asked whether that means committing their generated tables and short quotations with their notice beside them, "Yes"; and at 16:15, after the conditions of OpenType's terms on copying, posting and modifying had been put before him word for word, "These are specs for mainstream software, we should use them in this project for correctness". So FR12 holds for them as for every text: their tables are generated into `spec-data/` with each text's own notice in its `LICENSE.md` there (spec 003 FR14), and their short quotations, the sentence a unit does and no more, stand in `spec-data/` beside that notice, the Lean citing them by address. Before the first commit from one of the six others, its lane reads that text's own terms in full, and a condition beyond copying, posting and modifying goes to vjeux word for word first. Decided by vjeux, Dec 29 2026.

### DEC-6 — PDF, by vjeux's decision

vjeux, Dec 28 2026, 18:29 Paris, asked whether lean-web should get a `pdf` sub-project (PDF 2.0 with its JBIG2, CCITT fax and JPEG 2000 decoders, reusing fonts, raster, images, compression and crypto): "1 yes". FR1 lists it, FR9 gives its imports, and spec 070 says what it does. Asked in the same message whether to add other JavaScript runtimes (Deno, Bun, WinterTC's common API): "2 no". Decided by vjeux, Dec 28 2026.

### DEC-7 — SQLite, by vjeux's decision

vjeux, Dec 30 2026, 00:33 Paris, asked whether SQLite, which Node has inside as `node:sqlite`, should be written in Lean as a new part of the project: "add it to the list of subsystems we need to build". FR1 lists it, spec 006's map has its row, first in the queue, and its agent writes its spec, number 071, before any code: from SQLite's own documentation, which is in the public domain like its source and has the grammar of its SQL as diagrams, the file format, the types, the functions and the limits page by page, and from its source where the documentation says nothing. Until it is there, spec 021 FR17 says what `node:sqlite` does. Decided by vjeux, Dec 30 2026.

### DEC-8 — C and C++, by vjeux's decision

vjeux, Jan 1 2027, 13:02 Paris: "Can you create a new lane (with additional agent) for the C/C++ specification. It seems that most of the code is written in this language so we should have support for it too". The engines, the browsers and Node are written in them, so what such a program does can then be said from the two standards and not from a compiler. FR1 lists the part, spec 006's map has its row, and its agent, the 18th (spec 006 DEC-25), writes its spec, number 072, before any code.

**The texts** are the two final editions of ISO, which vjeux bought for it: ISO/IEC 9899:2024 (C23) and ISO/IEC 14882:2024 (C++23). Nothing here has their words (spec 003 FR14), and they are cited by clause and paragraph. The committees' last free drafts are read beside them, as a second copy of nearly the same words, and never in their place; they name no license either. C++26 is no standard yet, and comes when it is one. **What the two leave open** is said from the first type on, as spec 001 FR13 asks for, because both are full of it: what a compiler defines is a field of a profile, what is unspecified a choice from outside, undefined behavior a result of its own that names its paragraph, and a program that breaks a rule is refused. Decided by vjeux, Jan 1 2027.

### DEC-9 — Rust, by vjeux's decision

vjeux, Jan 1 2027, 13:19 Paris: "Does rust have a spec?", and at 13:24, after hearing of the two documents that it has: "Yeah do rust too with another lane". FR1 lists the part, spec 006's map has its row, and its agent, the 19th (spec 006 DEC-25), writes its spec, number 073, before any code.

**The texts** are the Rust Reference, as the pinned release has it, and the FLS, which the Rust project adopted in 2025; both are under MIT or Apache-2.0. The FLS says of itself that it is not meant to be the normative specification and names the Reference for that, so the Reference wins where the two say different things, and both are written whole. **Its library has no specification:** the Reference says that what it has is documented in its source. That source runs unchanged on the language, as Node's JavaScript does (spec 021 FR1, spec 006 DEC-22), and by hand comes only what its Rust cannot say. **What no text decides** is a result of its own: the Reference calls its memory model incomplete and its list of undefined behavior not exhaustive, and nobody here fills that with a guess or with a model that others have proposed. Decided by vjeux, Jan 1 2027; which text wins and that the library runs from its source are the coordinator's reading of the rules above.
