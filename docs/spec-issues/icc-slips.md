# Slips in the two versions of the ICC's profile format

**Clause**: ICC.1:2022 (version 4.4 of profiles) and ICC.1:2001-04 (version 2.4), by row. A place is named by its clause, and where that is long by the paragraph in it. The words of ICC.1:2022 are not ours to repeat, so the rows say what they mean.

**Signatures.** Both texts write each signature twice, as characters and as hexadecimal digits. In eight places the two are not the same.

| Place | The characters | The digits | Which are these characters | What is read |
|---|---|---|---|---|
| ICC.1:2022 9.2.49, a technology | `dcpj` | 64636A70 | `dcjp` | `dcpj`. Nothing that transforms a color looks at it |
| ICC.1:2022 10.3, the type of `cicp` | `cicp` | 636696370 | nine digits are no four characters | `cicp` |
| ICC.1:2022 10.9 | `dict` | 27646963 | a quotation mark and `dic` | `dict` |
| ICC.1:2022 10.13.1 | `mBA`, three characters | 6D424120 | `mBA` and a space | `mBA` and a space |
| ICC.1:2022 10.16.2.2, the set of curves | `cvst` | 6D666C74 | `mflt` | `cvst` |
| ICC.1:2022 10.21, a unit of density | `DN` and one space | 444E2020 | `DN` and two spaces | `DN` and two spaces |
| ICC.1:2001-04 6.1.5 | `YCbr` and a space | 59436272 | `YCbr` | `YCbr` |
| ICC.1:2001-04 6.5.13, a unit of density | `DN` and one space | 444E2020 | `DN` and two spaces | `DN` and two spaces |

**Other places.**

| Place | What it says | Why that is a slip | What is read |
|---|---|---|---|
| ICC.1:2022 10.16.2.2, paragraph 47, a piece of a curve with *n* values | The places of the values are given for 1 up to *n*, but without *n* itself, by the sign of the interval | Then the last value would have no place. The next paragraphs and 10.16.2.2's sentence on breaks have it stand at the end of the piece | with *n* |
| ICC.1:2022 8.4.2, its first sentence | The clause is about displays, and the sentence speaks of a profile for input | 8.3.2 has the tags of those, and asks for one only | a display |
| ICC.1:2022 10.17, its last note | It is about the parameters of a formula for a curve | `namedColor2Type` has none; `parametricCurveType`, the next clause, has the same note, without two of the three cases | as a note of 10.18 |
| ICC.1:2022 8.2 to 8.9, 9.2, 10.1, 10.2, 10.10, 10.12, 10.13, 10.18, 6.1, 6.2.3 | The numbers of clauses and tables that they lead to are one to three too small in most places: 9.2.34 for the white of the medium is 9.2.36, 10.8 for `lut16Type` is 10.10, 10.5 and 10.16 for the curves are 10.6 and 10.18, Table 65 for the formulas is Table 68 | `cicp` and `dict` came in with a later edition, and what stands behind them has other numbers since | the clause or table that has the name |
| ICC.1:2001-04 6.5.7 and 6.5.8, the matrix | “From this sum we take bits 31..16 as the unsigned integer result for X', Y', or Z'.” | So X, Y and Z go in with 16 bits, and what comes out is cut to 16 bits. A.1 says of what goes in: “The AToB results should not be rounded to the nearest encoding value.” Version 4 has the matrix without the bits | the sum itself, between 0 and 1 |
| ICC.1:2001-04 6.3.2.2, a display with L\*, a\* and b\* in between | “A multidimensional table tag must be included if the CIELAB encoding of the profile connection space is to be used.” | The tags that such a profile has to have are in no table of 6.3.2 | the tags of 6.3.1.3, which has the same for input |

**What the transcription does.** `subprojects/raster/crates/icc-texts` reads the signatures from both texts, compares the two forms, and has the eight places in `MISPRINTS`. `Raster.Icc.Pieces.at_`, `Raster.Icc.Element.run` and `Raster.Icc.Profile.required` do what the last column says.

**What others do.** skcms (28c68041) and Little CMS 2.16 know `mBA` with its space, and both leave out the matrix's rounding: skcms doesn't use that matrix at all, and Little CMS multiplies with floating-point numbers. Little CMS has `cvst`, `dict` and `cicp` by their characters. The profiles of the ICC itself that skcms has among its tests (`sRGB_v4_ICC_preference.icc`) have `mBA` with its space.

**Known elsewhere.** Not searched yet. We report nothing ourselves (spec 002 FR8).
