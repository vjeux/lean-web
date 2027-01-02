# Plan: fonts, shaping and glyph rasterization

Lane: fonts. The order of work is that of the units each step unlocks, across the whole of the texts (spec 002 FR18); each step names the requirements it serves and the test that shows it. The counts are of Dec 29 2026 and made from the texts themselves. `cargo xtask coverage Fonts` has those of OpenType's pages at any time: 1,589 units, of which 498 are transcribed and 496 closed, and 725 paragraphs that nobody has looked at. What holds the others back, the most first: 589 units have a sentence that says what should be and 506 one that says what must be, 178 are tables, 125 features, 119 instructions, 106 have steps, 41 a formula and 19 are tables of tags.

| Text | Units | Done of all |
|---|---|---|
| OpenType 1.9.1, 108 pages | structures: tables of types and names | 350 of 350 |
| the same | tables of masks, of other numbers with a meaning, and of the tags of tables | 63 of 67; the four of `SROUND` and `SCANCTRL` come with step 3 |
| the same | examples with their bytes | 60 of 60 |
| the same | opcodes, of 122 instructions | 0 of 219 |
| the same | registered features; tags of scripts, languages, baselines and values | 0 of 126; of 189, 665, 7 and 38 |
| the same, and the 27 shaping documents | pages on how a script is shaped | 0 of 24, and of 27 |
| Adobe's #5177 | operators of charstrings | 47 of 47 |
| Adobe's #5176 | formats of tables; operators of DICTs | 15 of 15; 52 of 52 by name, and 14 of them used |
| Apple's TrueType manual | tables for shaping: `morx`, `mort`, `kern`, `kerx`, `ankr`, `trak`, `feat`, `ltag` | all eight, in Lean by hand (`Fonts.Apple.*`); its sentences are not counted yet |
| WOFF 1.0, WOFF 2.0, Incremental Font Transfer | units of the texts | all 442, each read a second time |
| HarfBuzz's tests of shaping (its own, Adobe's, Unicode's) | lines | 0 of 5,835, of 276 and of 753 |
| OTS's fonts, good, bad and fuzzed | fonts | 0 of 426 |
| WPT's `css/WOFF2` | files | 0 of 909 |

1. **Every structure at once** (FR1, FR13, FR14, FR15, FR18, FR21, FR23): OpenType's are there, all 350. Shown by the suites `fonts/structures` and `fonts/values`, row by row, `fonts/examples`, byte by byte, and `fonts/tables`, which reads every table of 1,055 real fonts and asks that no byte is read twice and none by nothing. Apple's 107 and WOFF's 8 are next. Then the rest of these pages by area: the sentences that say what must be, cited where the library does it or among the open points, so that the sections count as done too.
2. **Every tag and feature** (FR15, FR23), generated: 1,025.
3. **Every instruction at once** (FR4): the 219 opcodes, by the standard and by FreeType's interpreter in its versions 35 and 40, with `fpgm`, `prep` and the control values. Shown by `instruction_cases`, one for each, and by `hinted_outlines_match_freetype`, for each version and rendering mode, on fonts whose instructions were written by hand (Liberation, DejaVu) and by ttfautohint (Noto).
4. **Layout** (FR6, FR15, FR16, FR17): every lookup type of `GSUB` and `GPOS`, contexts, flags, `GDEF`, `BASE`, `kern` and `FeatureVariations`; then the models of all scripts, each from its document; then Apple's `morx`, `kerx`, `trak` and `ankr`. Shown by `suite harfbuzz/shaping`, all 6,864 lines of it, and by `corpus_shaping_matches_harfbuzz`.
5. **WOFF, WOFF2 and the sanitizers** (FR11, FR12), over `Compression`. Shown by the suite `wpt/css/WOFF2`, whose files have the font that each one decodes to, or say that it has to be refused, and by `sanitizer_refusals_match`.
6. **Color and bitmaps** (FR5, FR21): `COLR` of both versions as paints for `Raster`, `CPAL`, `sbix`, `CBDT` and `CBLC`, `EBDT` and `EBLC`, `SVG `. Shown by `color_glyphs_match` and `bitmap_strikes_match_freetype`.
7. **FreeType's rasterizers and its other hinters** (FR4, FR8, FR20): the smooth one, the monochrome one with its drop-out control, and the LCD modes; Adobe's hinter for CFF, and the automatic hinter, which light hinting takes; what each profile does with a mask (gamma, contrast, subpixel positions). Shown by `glyph_images_match_freetype`, by `hinted_outlines_match_freetype` in light mode and on CFF fonts, and by a theorem that the smooth rasterizer adds up the area of the lines it is given.
8. **Mathematics, matching, fallback and loading** (FR7, FR14, FR18, FR19, FR22): `MATH` and the algorithm that stretches glyphs; CSS Fonts' matching, `@font-face`, `font-display` with time as choices, synthesized styles, and each profile's fallback lists. Shown by `math_table_matches_harfbuzz` and by the `css/css-fonts` directory of WPT.
9. **Browsers** (FR9, FR22). Text drawn by each pinned browser against its profile. Shown by `xtask differential chromium --text`.

Beside these goes what is there of the outlines. A glyph is a path of `Raster` at a size, whose exact coverage that library computes (FR8). Next are the outlines as FreeType loads them without hints (FR2, FR3), which `outlines_match_freetype` and `variable_instances_match_freetype` compare with the library. The one example that `fonts/examples` leaves out, a whole table `CFF2`, comes with these, when its DICTs and charstrings can be shown token by token. The interface of FR24 grows with the steps: outlines and metrics are there, shaping comes with 4, masks with 7, matching with 8.

## Decisions

- **A structure is written once, by the standard.** `fonts-tables take` brings the rows of the pages' tables into `spec-data/`, and `fonts-tables gen` writes from them `record TableRecord in "otff" "TableRecord" where tableTag : Tag …`, which makes the Lean structure, its reader and the list of its rows. An offset comes with what it leads to, `Offset16 → Coverage`, and with where it counts from when that is not the start of its own table; so one function walks over any table of a font. What the pages say in prose is in `prose.txt` of the generator, one line for each such thing. A suite asks the library for its rows and compares them with the pages again, so a structure that is missing, or written by hand and wrong, is found. `fonts-pages` reads a page into pieces that print themselves, down to the stars around a word, and refuses one that does not come out byte by byte as it went in; so the reader that both use loses nothing on the way.
- **Of Microsoft's pages only the rows of tables are in the repository**, in `spec-data/opentype/`, with the notice and the terms beside them (spec 060 DEC-5). So a build needs no pages. The same holds of the tables of Adobe's two notes in `spec-data/cff/`: a program can not read these PDFs yet, but the notes give every operator, code and string twice, and the generator refuses rows that do not agree. What they say once, the operands and defaults of the operators of dictionaries, what the operators of charstrings take and leave, and the six limits of an interpreter, is only held by the comparison with the text of the PDFs, which two of us have made with programs of their own; five of the limits have a test in the kernel, and the sixth a theorem. Comments name a sentence by its number in its section, `` `otff#table-directory/20` ``, instead of quoting it, and the suite `fonts/structures` refuses an address that no page has; `fonts-check coverage … --sentences` prints them with their numbers. Microsoft replaces its pages, so a machine without a copy gets it from one that has it, as long as no address has them for good.
- **Records shorter than their fields are a fault.** Where the font itself says how many bytes a record has (`fvar`, `STAT`, `MVAR`, `hdmx`), longer ones have something new at their end, and shorter ones would lie in each other.
- **A read beyond the end is a fault, never a zero.** Bytes are read through windows that cannot reach outside of the file, and a table's arrays are inside of it before anybody asks for an element. What an engine does with a broken font is its sanitizer's business (step 5).
- **The standard's answer and each engine's are two functions.** An outline from the file is exact, on rational numbers. FreeType scales to 1/64 of a pixel, rounds at each step, and cuts CFF coordinates to whole units first; its profile does the same steps on integers (`Fonts.FreeType`). Nothing falls back from one to the other.
- **What the libraries do comes from their sources in parts, and from running them in others.** Which module follows which file, and how that is known, is in the notices of FreeType, HarfBuzz, skrifa, Skia and Chromium in `spec-data/` (spec 003 FR14), at the versions of `external.toml`; where nobody recorded it, they say so. Since Jan 1 2027 no more files of theirs are followed until vjeux has answered a question about licenses: what they do is asked from outside, with a font and the numbers that come of it, and a cause that only the source could tell is called open. So the ports that this plan speaks of elsewhere, of the hinters for one, wait as well. A place where they differ from a document is written down with both, and the browser profiles follow the engines (DEC-3).
- **A charstring runs into steps.** The interpreter gives the stems, masks, lines and curves in order. The exact outline and Adobe's hinter both read them. The numbers are rational and nothing is rounded; an engine's own interpreter is a port of its code, with its arithmetic, in the engine's namespace.
- **Limits have names**: subroutines inside of each other, the argument stack, composite glyphs inside of each other, instructions run. Each engine's are in its profile.
- **References are compared by glyph, and kept as data.** What FreeType and HarfBuzz give for a small corpus is in `tests/`, so a landing needs neither of them nor a C compiler. The cycle builds them from their pinned sources with the machine's compiler and compares on the whole corpus.

## What the pinned browsers do

Annex I of the spec has it, from the sources of each version. What it means for the order of work:

- **Chromium on Linux** draws a page's fonts from outlines that skrifa reads and hints, and Skia makes the pixels. So its glyph images are Raster's Skia over outlines from here, and skrifa's hinting has to be compared with FreeType's, which it ports.
- **Firefox and WebKit on Linux** load the system's FreeType, so the comparison runs them with the pinned one, and step 7 is about both.
- **Shaping** is HarfBuzz's in all three; its versions differ, and `external.toml` pins the newest.

## Needed from other lanes

- **raster**: `Raster.Path` and `Raster.coverage` with their theorems (agreed); Skia's coverage of paths (step 9); paints, gradients, clips and composite modes for `COLR` version 1 (step 6).
- **compression**: zlib and Brotli decoders (step 5, on `main`).
- **unicode**: for shaping, general category, script and script extensions, combining class, decomposition and composition, joining type and group, Indic syllabic and positional category, default ignorable, mirroring, vertical orientation and the emoji properties (step 4).
- **crypto**: the reader of PDFs, for `coverage` over Adobe's notes (spec 004 FR25). Inputs come into `external.toml` with the step that needs them: the OpenType specification, Apple's manual, FreeType, HarfBuzz, OTS, and the font corpus.

## Not yet

- **What the fifth edition of ISO/IEC 14496-22 added** (July 2026): fonts of more than 65,535 glyphs (`GLYF`, `LOCA`, `MAXP`, `HMTX`, `DMAP` and the like), cubic curves in `glyf`, `VARC`, and version 2 of `avar`. OpenType 1.9.1 has none of them. FreeType and HarfBuzz read them, and so may browsers. ISO sells the text; its authors' proposals are public.
- **PNG inside of `sbix` and `CBDT`, and SVG documents.** `Fonts` gives the bytes and where they go; `Images` and spec 023 draw them. `Fonts` does not import `Images`.
- **What to do with tables that no browser reads**: `JSTF`, `MERG`, `PCLT` and `hdmx` beyond what FreeType takes from them. Their structures are read like all others. `DSIG`, `EBSC` and `VDMX` have what their pages say of them (Jan 1 2027): `Font.signatures?` gives what a signature is about, and whether it is right is for spec 063.
