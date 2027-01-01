# Plan: PDF (spec 070)

Lane: pdf. Everything is in `subprojects/pdf/`. The text first, whole, by form (spec 002 FR18, spec 060 FR12); viewers and corpora last.

## The texts and their units

Counted from the texts on Dec 30 2026.

| Text | What it has |
|---|---|
| ISO 32000-2:2020 | 1,248 units: 459 tables, 306 of them with 1,712 entries of dictionaries; 757 clauses with text of their own and 15 pages of corrections, of which 607 ask for something, and 74 have figures; 17 remarks that put something in. 635 corrections are marked in the text |
| ISO/TS 32001 to 32005 | extensions: hashes, signatures, AES-GCM, integrity, structure types of both namespaces |
| T.4 clause 4 and T.6 | the same 195 code words for lengths of runs in both, 9 modes, 11 code words of the uncompressed mode, 1 flow chart |
| T.88 | 70 tables, 14 pictures of templates, 42 of structures and fields, 22 flow charts |
| T.800 (2019) | 4,927 sentences, of which 3,676 count (DEC-10) |
| T.801 (2021) | 7,308 sentences, of which 1,351 count (DEC-11) |

## Steps, in the order of the units that each unlocks

1. **The tables of entries of ISO 32000-2** (FR3): 1,712 entries by one reader, `crates/pdf-tables`. **Done.** The text is a tagged PDF, so its own marks say what is a table, a row and a cell, and its corrections are marks too. A cell of the third column has a form: required or not, since which version, default value, possible values. `phrases.txt` has what each form means, and `xtask gen --check` prints every cell back. All of the parentheses are terms, and so are 352 lists of values and 352 defaults. 3,961 sentences are none, or say more than their term.
2. **Its other tables** (FR3): 138 with a number, of some 60 forms, and 15 without one. **Done:** 127 tables with 2,121 rows are lists of `Pdf.Gen`, by the lines of `rows.txt`, 12 only show something, and 14 small ones are read with their clause. Many facts stand in two tables, and `Pdf.DataTest` says that both agree.
3. **Its clauses and annexes** (FR1, FR2, FR5, FR8 to FR16, FR18, FR24 to FR26). **Written**, but for one filter of pictures, which is the text of step 6: 7.4.9. Each definition names the sentences that it does by their numbers, and `pdf-tables read open all` lists those that nothing names. What asks for nothing by its words, a figure, a small table and a correction outside of the tables have a line in `spec-data/iso32000-2/`, as do sentences whose Lean names no number. A second agent reads all of it, by `cargo xtask coverage --show iso32000-2 <clause>`.
   - What it still needs from others: the programs of fonts, connected to `Fonts`; the reader of ICC profiles (`Raster`); revision 6 with passwords outside of ASCII (SASLprep, RFC 4013); AES-GCM and the code against changes (ISO/TS 32003 and 32004).
   - Nothing of clauses 8 to 14 was compared with another program or run on files of others yet. `Pdf.PageTest` and `Pdf.DocumentTest` have small ones whose results were worked out from the text.
4. **T.4 and T.6** (FR5): the code tables from the text by `crates/itu-tables`, which finds the same words in both; the modes, the decoder of a picture and an encoder. **Written:** every sentence of T.4's 4.1 and 4.2 and of T.6 has a line in `spec-data/`, and `scope.txt` says what of T.4 is about paper, telephone lines and modems.
5. **T.88** (FR6): the fields of segments, the tables of Annexes B and E, then the procedures of clause 6 and Annexes A to E. **Written:** every sentence that counts (DEC-9) has a line in `spec-data/` or is named where it is done, an encoder writes every kind of segment for the tests, and `pdf/jbig2` compares with PDFium's decoder.
6. **T.800** (FR7), the edition of 2019 (DEC-5): the markers and boxes of Annexes A and I, then packets, the arithmetic coder and the passes of Annexes B to D, then the wavelets, colors and regions of Annexes E to H. **Written**, with what the baseline of JPX adds from T.801 (DEC-11), and every stream, profile and file of T.803 passes that isn't for T.814 or for more of T.801.
7. **What viewers do beside the text** (FR4, FR11, FR14, FR17 to FR19), and what measures (FR21): the ITU's conformance streams, the Arlington model against step 1, the corpora of PDFium and pdf.js.

Theorems (FR22) come with the step that has what they are about.

## What this needs from others

- **raster**: bounds of roots, angles and logarithms (`Raster.Real`), for functions.
- **fonts**: glyphs by their name and by their number, and the fonts that viewers draw as FreeType does. Type 1 fonts are ours, with an interpreter of their own: their charstrings differ from those of Type 2 in more than a few operators (FR10).

## Not yet

- JavaScript in documents and XFA stop by name (FR16).
- Files that public keys encrypt open with a function from outside that opens an envelope (7.6.5), and stop by name without one; so does revision 5 of the standard security handler, which no standard describes (FR8).
