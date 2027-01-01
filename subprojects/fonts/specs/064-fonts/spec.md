**ID**: `064-fonts` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: fonts · **Builds on**: spec 060, spec 061, spec 062, spec 065

# Fonts, shaping and glyph rasterization

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Text from a font file to pixels: font files read as the OpenType specification defines them, glyph outlines and their hinting, variable and color fonts, shaping by OpenType Layout and the script shaping models, font matching and fallback, and glyph rasterization, a TrueType rasterizer with its bytecode interpreter included. Layout measures text with it (spec 022 FR11) and frames draw text with it (spec 023 FR15), so a browser's text can be checked glyph by glyph against its profile. A standalone sub-project (spec 060).

There are two answers to most questions here, and both are given. The standards say what a font means: an outline is a set of curves with exact coordinates, a delta is a rational number. A browser computes something close to it, with the arithmetic, the limits and the errors of the libraries it is built on. The first is what theorems are about; the second is a function of the browser's profile, compared bit for bit with the library.

## Terms

- **OpenType**: the OpenType specification 1.9.1 as Microsoft publishes it, with the parts it includes by reference (Adobe Technical Notes #5176 "Compact Font Format" and #5177 "Type 2 Charstring Format", TrueType's instruction set). ISO/IEC 14496-22 (Open Font Format) is the same text up to its fourth edition; what its fifth edition adds is listed under "Not in this spec yet".
- **Apple's manual**: Apple's TrueType Reference Manual, for the tables that only Apple's systems define (`morx`, `kerx` and the rest of Annex A) and as a second text for the instruction set.
- **Script shaping models**: the documents that specify shaping for scripts that need more than OpenType's lookups: Microsoft's script development pages, and the "OpenType shaping documents" project, which describes what shaping engines do in more detail. Annex D says which document covers which script.
- **Unit**: the unit of a font's coordinates; `head.unitsPerEm` of them are the em.
- **Instance**: a place in the variation space of a variable font, in normalized coordinates of 1/16384.
- **Fault**: why something cannot be read or run; each has a name (Annex G).
- **Reference library**: a library that a browser is built on, whose source is open and pinned (FreeType, HarfBuzz, OTS, skrifa, HarfRust, Graphite). A closed one (CoreText, DirectWrite) is a **closed engine**: its output is compared with, and nothing is transcribed from it (spec 003 FR14).
- **Font corpus**: pinned font families used to test this spec: Noto, the families WPT uses (Ahem among them) and a sample of web fonts (spec 003 FR7).
- **Coverage**: the fraction of a pixel that a glyph's outline covers, from 0 to 1.
- **Run**: a piece of text with one font, one size, one script, one language, one direction and one set of features.

## Requirements

- **FR1 — Font files.** sfnt files of every version (0x00010000, `OTTO`, `true`), collections of versions 1 and 2, and every table that layout or rendering reads MUST be parsed as their specifications define: the tables that Annex A marks as read, in every version and format it names. A table that Annex A marks as not read has its reason there. A structure MUST be written in Lean as the standard's own table (FR23), a read beyond the end of a table or the file is a fault and never a zero, and tables that need each other (`maxp` and `loca`, `hhea` and `hmtx`, `fvar` and `gvar`) MUST agree or be a fault. Checksums MUST be computed, and MUST NOT decide whether a font loads: none of the browsers of Annex I compares them.
- **FR2 — Outlines.** TrueType outlines (on-curve and off-curve points with the implied points between two off-curve ones, contours of any start) and composite glyphs (offsets and matched points, the three forms of scale, scaled and unscaled offsets, `USE_MY_METRICS`, nesting), and CFF and CFF2 outlines through an interpreter of the Type 2 charstring language (every path, flex, hint, arithmetic, storage, conditional and subroutine operator; CID-keyed fonts with their Font DICTs, matrices and FDSelect formats 0, 3 and 4; the accented characters that `endchar` can stand for; CFF2's `vsindex` and `blend`), MUST give each glyph's outline exactly, on rational numbers. The four phantom points of a TrueType glyph are part of its outline. Per profile, the outline MUST also be given as the reference library loads it at a size, with its roundings.
- **FR3 — Variations.** Variable fonts MUST be instanced by the OpenType variations model, by every mechanism of Annex F: the axes and named instances of `fvar`, the two steps of normalization with `avar` and the rounding to 2.14, `gvar` with the inferred deltas of untouched points and with the deltas of components and phantom points, `cvar`, the item variation store with `HVAR`, `VVAR`, `MVAR`, `BASE`, `GDEF`, `GPOS` and `COLR`, `FeatureVariations`, CFF2's `blend`, `STAT`, and CSS's `font-variation-settings`, `font-weight`, `font-width`, `font-style`, `font-optical-sizing` and `font-named-instance` (FR15). Theorems MUST state that a region's scalar is between 0 and 1, and that the default instance of a font whose regions are in order is the font without its variations. Per profile, the reference library's arithmetic MUST be followed (FreeType keeps 16.16 coordinates where the standard rounds to 2.14).
- **FR4 — Hinting.** The TrueType instruction set MUST be interpreted as OpenType and Apple's manual define it: all instructions of Annex B, the graphics state with its defaults, the stack, the storage area, the control value table and its scaling, the two zones, `fpgm`, `prep` and glyph programs, composite glyph programs, `cvar`'s effect on the control values, and what a program leaves behind for the next one. The interpreter's version and modes of each profile MUST be profile parameters: FreeType's versions 35 and 40 with version 40's backward compatibility, the rendering modes (normal, light, mono, LCD horizontal and vertical), the answers of `GETINFO`, and no hinting at all. The hinter of CFF outlines (Adobe's, in FreeType and skrifa: blue zones, stems, hint and counter masks, stem darkening) and the automatic hinter (which browsers use for light hinting and for fonts without instructions) MUST be given for the profiles that use them. Limits MUST be named limits (Annex G; spec 011 FR8).
- **FR5 — Color fonts and emoji.** `COLR` versions 0 and 1 with `CPAL` (palettes, their types, CSS's `font-palette` and `@font-palette-values`), the bitmap glyphs of `sbix` and `CBDT`, and the documents of `SVG` MUST render as their tables define; Annex E has every paint and every bitmap format. `COLR` version 1's graph MUST be given to spec 065 as paints, with its clip boxes, its variable paints, and a fault for a cycle. PNG and JPEG data goes to spec 066 and SVG documents to spec 023 FR4, each with the place and scale that the table gives it. When a font has several of these tables, the profile MUST say which one is used, and `font-variant-emoji` and the variation selectors U+FE0E and U+FE0F MUST decide between text and emoji presentation.
- **FR6 — Shaping.** A run MUST be turned into positioned glyphs by OpenType Layout, with every lookup type, format and flag of Annex C, `GDEF`'s classes, mark sets and caret positions, and `BASE`; by the script shaping models of Annex D (normalization, joining, syllables, reordering, the features in their stages, dotted circles for broken syllables); by the older `kern` table and by fallbacks for fonts without the tables they need (marks placed by their classes, Arabic presentation forms); and by Apple's `morx`, `kerx`, `trak`, `ankr`, `feat` and `ltag`, and Graphite's tables, where a profile shapes with them. The script and language of the run MUST choose OpenType's script and language system as the profile's library does (Annex D). The features that apply, and to which characters, come from FR15.
- **FR7 — Font matching and fallback.** CSS Fonts 4's font matching algorithm (§5: names matched without case, width, style, weight and size in this order, faces with ranges, composite faces with `unicode-range`), its cluster matching (§5.3), its rules for private-use characters and the first available font, `@font-face` with all its descriptors, `local()`, generic families, and each profile's system fallback (the fonts its operating system offers and the order in which they are asked, as data) MUST decide which font draws each character. `font-size-adjust`, the metric overrides (`ascent-override`, `descent-override`, `line-gap-override`, `size-adjust`) and `format()` and `tech()` in `src` MUST have their effects.
- **FR8 — Glyph rasterization.** Each glyph MUST be rasterized to its exact coverage (the area of each pixel inside the outline, with the nonzero rule) and, per profile, to the coverage its engine's rasterizer computes: FreeType's smooth rasterizer, its monochrome rasterizer with drop-out control and its LCD modes and filters for the profiles that use FreeType; Skia's for glyphs drawn as paths (spec 065 FR2); and an allowed set within a stated tolerance for closed engines (spec 001 FR13). Gamma, contrast, LCD subpixel rendering, the positions between pixels that a glyph can have, and when a glyph is drawn as a path instead of a mask MUST be profile parameters. Theorems MUST state that every coverage is between 0 and 1 and that the exact coverage of a pixel is the area of the outline inside it.
- **FR9 — Conformance.** HarfBuzz's shaping tests and the shaping of the font corpus MUST give what HarfBuzz gives (DEC-3); the glyph images of the font corpus MUST equal FreeType's, bit for bit, under the profiles that use FreeType; the suites of Annex H MUST run, each at the version `external.toml` pins; WPT's `css/css-fonts` and `css/css-text` MUST run through spec 022 FR22; `cargo xtask differential <browser> --text` MUST compare text drawn by the browsers with what their profiles give.
- **FR10 — Faults and limits.** Every way in which a font, a table, a program or a run can fail MUST be a fault with a name, and Annex G MUST list them with what happens then: the font is refused, the table is ignored, the glyph is empty, or the operation has no effect. Where the standard says what a reader does, it says so with its section; where it is silent, each profile's behavior is written down. Every limit (nesting, stack, instructions, operations) MUST be a named limit whose value is a parameter of the profile, and reaching one MUST be reported (spec 002 FR13). Every load and every run MUST end, whatever is in the font.
- **FR11 — Sanitizers.** A font that a browser's sanitizer refuses MUST be refused as it does, and a table that it drops MUST be dropped: OTS's checks, table by table, for the browsers that use OTS, with the tables that each browser passes through unchecked (Annex I), and the checks that HarfBuzz, FreeType and skrifa make themselves when they load a table. The sanitized font's bytes are not an observation; what loads and what is dropped is.
- **FR12 — WOFF and WOFF2.** Both formats MUST be decoded as W3C's WOFF 1.0 and WOFF 2.0 define them: headers and directories, 255UInt16 and UIntBase128, the known tags, collections, one Brotli stream for all tables (spec 062), the transformed `glyf`, `loca` and `hmtx` tables with the triplet encoding of coordinates, bounding boxes that are left out, the overlap bits, the rebuilt checksums, the metadata block (parsed, with no effect) and the private block (ignored). Each condition under which a user agent MUST reject a file is a test of its own. A theorem SHOULD state that decoding what the encoder of the tests writes gives the tables back.
- **FR13 — Characters to glyphs.** `cmap` MUST be read in all its formats (0, 2, 4, 6, 8, 10, 12, 13, 14), and the subtable that is used MUST be the one the profile's library picks, by platform and encoding, with what each does for symbol fonts (3, 0), Mac encodings and Arabic private-use mappings. Variation sequences (format 14, default and not) MUST choose their glyph. A character without a glyph is glyph 0, and what is drawn then is the profile's. Glyph names (`post` versions 1, 2, 2.5 and 3, CFF's charset) MUST be read, for tests and for tools.
- **FR14 — Metrics.** Layout needs numbers, and each MUST have its source: advances and bearings (`hmtx`, `vmtx`, `VORG`, with their variations); ascent, descent and line gap, with each platform's choice among `hhea`, `OS/2`'s typographic values and its Windows values, `USE_TYPO_METRICS`, and its rounding; x-height, cap height, the advances of `0` and `水` (U+6C34), underline and strikeout position and thickness, subscript and superscript sizes and offsets, and `BASE`'s baselines, each with what a profile takes when the font does not say. Advances MUST be given both as the font has them and as the profile rounds them.
- **FR15 — Features and variations from CSS.** CSS Fonts 4 §7.2's order of precedence MUST be followed: default features; `font-weight`, `font-width` and `font-style` as axes; the language; the descriptors of `@font-face`; `font-language-override`; `font-optical-sizing`; `font-variant` with all its longhands (`font-variant-ligatures`, `-caps`, `-numeric`, `-east-asian`, `-position`, `-alternates` with `@font-feature-values`, `-emoji`) and `font-kerning`; properties such as `letter-spacing` that turn off optional ligatures; `font-variation-settings`; `font-feature-settings`. `letter-spacing`, `word-spacing` and `text-spacing-trim` change advances after shaping as spec 022 FR11 asks.
- **FR16 — Runs, clusters and carets.** Text MUST be cut into runs where the font, the script (UAX #24, with each profile's rules for characters of common script, paired brackets and emoji), the language, the direction (spec 061), the orientation or the features change, with the text around a run as its context. Each glyph MUST say which characters it stands for, by the profile's cluster level, so that layout can break lines, place carets inside of ligatures (`GDEF`'s caret positions, or equal parts), select text and take text apart; and where a line can be broken without shaping again MUST be known.
- **FR17 — Vertical text.** For vertical writing modes the features `vert`, `vrt2`, `vkna`, `vpal` and `vhal`, vertical advances and origins (`vhea`, `vmtx`, `VORG`, and what each profile takes without them), the orientation of each character (UAX #50 with `text-orientation`) and the glyphs that are turned sideways MUST be given.
- **FR18 — Mathematics.** `MATH` MUST be read completely: its constants, italics corrections, accent attachment, extended shapes, kerning by corner, glyph variants and assemblies in both directions, with the algorithm that stretches a glyph to a size (MathML Core §5.3.2), for spec 022 FR8's layout of mathematics.
- **FR19 — Loading.** What CSS Fonts 4 §4 and CSS Font Loading 3 say of loading MUST be followed: which `@font-face` rules load and when, `font-display` with its block, swap and failure periods as choices of time (spec 014), the order of `src`, data and blob URLs, fetches with their CORS rules (spec 020 FR8), `FontFace`, `FontFaceSet`, their promises and events, and that text is drawn again when its font arrives.
- **FR20 — Synthesized styles.** Bold, oblique, small capitals, and superscript and subscript forms that the font does not have MUST be made as each profile makes them (by how much an outline is made wider at each size, the angle of the slant, the sizes of small capitals), only when `font-synthesis` allows it.
- **FR21 — Bitmap glyphs.** The bitmap strikes of `EBLC` and `EBDT` in all their formats, which strike is used for a size, and when a profile draws bitmaps instead of outlines MUST be given; a profile that never does says so.
- **FR22 — Profiles.** What each profile pins MUST be data with its source (Annex I): the versions of its libraries, how they were compiled, their settings, what comes from the operating system, and which part of a font goes to which library. A library that a browser takes from the operating system MUST be a version of the profile like the others, and the comparison MUST run the browser with that version.
- **FR23 — Structures as data.** Each structure of OpenType, and each table of masks and of other numbers with a meaning, MUST be generated from the rows of the standard's own table, with its types and names (spec 003 FR8). These rows MUST be taken from the pinned pages by a program and stand in `spec-data/` with their notice (spec 060 DEC-5), and a check MUST take them again and compare wherever the pages are there. The program reads whole pages, and MUST print each page that it has read and compare it with the file, byte by byte, so that nothing of a table is lost before a row is made of it. A version that the page gives a major part is one of these rows, and a reader made from them MUST refuse every other major version. What the pages say of them only in prose, such as how many elements an array has, when a field is there and what an offset leads to where its row does not say it, is written by hand beside the generator, in words of our own; an offset in a record whose start neither the page nor these words say MUST stop the generator. Nothing else of the pages is in the repository, but for the rows of examples that are wrong, in `CORRECTIONS` and on their page in `docs/spec-issues/`: a comment MUST name what it follows by its address, `` `gvar#processing` ``, and a sentence that says what has to be by its number there, `` `gvar#processing:2` ``; an address that no page has MUST stop the suites. The operators of CFF and the strings, encodings and charsets that it has built in MUST be generated in the same way from the tables of Adobe's notes; until a program takes these from the notes, which are PDFs, the generator MUST compare what the notes say twice, and somebody else compares the rows with them. A page's structure that nobody says anything of, and words that lead to nothing known, MUST stop the generator. A test MUST compare every structure of the library with the pages, row by row, by a request to the library itself. The tables of the script models, the feature and script and language tags, OpenType's mirroring pairs and the known tags of WOFF2 are generated from their sources (spec 003 FR8).
- **FR24 — What other parts use.** The interface of "The shape in Lean" MUST be what spec 022 and spec 023 code against: total functions on `ByteArray` and plain data, no state that is not in the arguments, faults as values, and results that the kernel can compute on small fonts.
- **FR25 — Incremental Font Transfer.** W3C's Incremental Font Transfer MUST be transcribed whole: the patch map in both formats with its sets of characters, features and parts of the design space, and the URL templates; which patch comes next, and which ones can come together; the application of patches to tables and to glyphs, with the checks that make one fail; what a client asks a server for, and which text a font can show meanwhile; and what the text asks of whoever makes such a font, as rules that a font holds or breaks. No pinned browser does it: `font-tech(incremental)` is false in Chromium 159, which has the code switched off, and in Firefox 162, and WebKit 2413's library does not have the word.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `Fonts.Run.AnswersTest.rules_of_a_font`, `Fonts.Run.AnswersTest.merged_glyphs`, `Fonts.Rules.Test.each_font_breaks_its_rules`, `Fonts.Rules.Test.each_rule_has_a_font` (what the pages ask of whoever makes a font, 212 rules, each with a font that breaks it), `Fonts.FileTest.files_and_collections`, `Fonts.FileTest.versions_that_are_read`, `Fonts.FileTest.versions_that_are_refused`, `Fonts.FileTest.versions_of_os2`, `Fonts.FileTest.checksums_of_tables`, `Fonts.Run.WalkTest.words_that_are_said_once`, `Fonts.VariationsTest.metrics_and_axes_agree`, `Fonts.VariationsTest.regions_of_a_row`, `Fonts.VariationsTest.maps_of_bearings`, `Fonts.VariationsTest.versions_of_variations`, `Fonts.TrueType.Test.outlines_and_axes_agree`, `Fonts.TrueType.Test.outlines_by_the_version`, `Fonts.TrueType.Test.unknown_fvar`, `Fonts.TrueType.Test.faults_of_locations`, `Fonts.TrueType.Test.faults_of_gvar`, `Fonts.Cff.Test.tables_agree`, `Fonts.Cff.Test.both_versions`, `Fonts.Cff.Test.operators_that_cff2_does_not_have`, `Fonts.Cff.Test.operators_of_another_dict`, `Fonts.Cff.Test.offsets_of_an_index`, `Fonts.Cff.FaultTest.faults_of_tables`, `Fonts.Cff.Test.formats_of_encodings`, `Fonts.Cff.Test.supplements_of_encodings`, `Fonts.Cff.Test.standard_encoding`, `Fonts.Cff.Test.standard_encoding_by_number`, `Fonts.Cff.Test.expert_encoding`, `Fonts.Cff.Test.encoding_of_a_cid_font`; small tables: `Fonts.TableTest.corrections_of_device_tables`, `Fonts.TableTest.offsets_of_records`, `Fonts.TableTest.strings_of_a_name_table`, `Fonts.TableTest.places_of_images`, `Fonts.TableTest.sizes_that_the_font_says`, `Fonts.TableTest.null_offsets`; versions of tables: `Fonts.VersionTest.major_versions`, `Fonts.VersionTest.major_versions_of_the_others`, `Fonts.VersionTest.major_versions_of_other_forms`, `Fonts.VersionTest.versions_of_one_number`, `Fonts.VersionTest.fields_of_versions`; the standard's rules for a directory: `Fonts.DirectoryTest.checksums_of_a_directory`, `Fonts.DirectoryTest.a_font_that_keeps_every_rule`, `Fonts.DirectoryTest.rules_for_records`, `Fonts.DirectoryTest.rules_for_places`, `Fonts.DirectoryTest.what_a_directory_can_have`, `Fonts.DirectoryTest.rules_in_a_collection`, `Fonts.DirectoryTest.tables_in_each_other`, `Fonts.DirectoryTest.signature_of_a_collection`, `Fonts.DirectoryTest.tables_that_are_missing`, `Fonts.DirectoryTest.rules_for_checksums`, `Fonts.DirectoryTest.fields_for_a_search`; what is between tables, for all places that they can have: `theorem Fonts.Places.between_areBetween` and `theorem Fonts.isApart_saysApart`, with wrong ones in `theorem Fonts.Places.end_of_the_one_before_is_wrong` and `theorem Fonts.ranges_without_bytes_are_apart`; runs of glyphs that are merged: `theorem Fonts.Merg.mergeGroups_areTheRun`, with a wrong one in `theorem Fonts.Merg.groups_without_a_glyph_are_wrong`, and `Fonts.TableTest.groups_of_glyphs`; `suite fonts/tables` (every table of the font corpus and of HarfBuzz's fonts: each byte is read as one number, or fills up), `a_table_is_read_whole`, `Fonts.Run.MarksTest.numbers_that_share_bytes`, `Fonts.Run.MarksTest.numbers_outside_of_a_table`, `Fonts.Run.MarksTest.ranges_that_nothing_reads`, `a_file_names_its_tables`; `suite fonts/examples` (the bytes of the standard's examples); names, languages and signatures: `Fonts.SaidTest.texts_of_a_name`, `Fonts.SaidTest.tags_of_languages`, `Fonts.SaidTest.languages_of_a_font`, `Fonts.SaidTest.signatures_of_fonts`, `Fonts.SaidTest.signatures_of_collections` | unit, proof, conformance |
| FR2 | `Fonts.Cff.Test.the_font_of_the_note`, `theorem Fonts.Cff.Test.fonts_of_a_set`, `theorem Fonts.Cff.Test.synthetic_fonts`, `theorem Fonts.Cff.Test.defaults_of_dicts`, `theorem Fonts.Cff.Test.widths_of_glyphs`, `theorem Fonts.Cff.Test.paintings`, `Fonts.Cff.Test.names_and_cids`, `Fonts.Cff.Test.examples_of_stems`, `Fonts.Cff.Test.examples_of_counters`, `theorem Fonts.Cff.Test.common_matrices`, `Fonts.Cff.Test.boxes_of_fonts`, `Fonts.Cff.Test.rules_for_makers`, `Fonts.Cff.Test.rules_for_names`, `Fonts.TrueType.Test.triangles_outlines`, `Fonts.TrueType.Test.descriptions_of_glyphs`, `Fonts.TrueType.Test.scales_of_components`, `Fonts.TrueType.Test.offsets_of_components`, `Fonts.TrueType.Test.components_by_points`, `Fonts.TrueType.Test.metrics_of_a_component`, `Fonts.TrueType.Test.metrics_of_the_last_component`, `Fonts.TrueType.Test.metrics_of_a_turned_component`, `Fonts.TrueType.Test.phantom_points_that_are_scaled`, `Fonts.TrueType.Test.vertical_phantom_points`, `Fonts.TrueType.Test.phantom_points_without_vertical_metrics`, `Fonts.TrueType.Test.left_bearings`, `Fonts.TrueType.Test.instructions_of_composites` (TrueType); `Fonts.Cff.Test.charstrings_outlines`, `Fonts.Cff.OperatorTest.numbers_of_charstrings`, `Fonts.Cff.OperatorTest.moves_and_widths`, `Fonts.Cff.OperatorTest.lines_of_charstrings`, `Fonts.Cff.OperatorTest.curves_of_charstrings`, `Fonts.Cff.OperatorTest.flexes_of_charstrings`, `Fonts.Cff.Test.flexes_by_size`, `Fonts.Cff.Test.directions_of_flexes`, `Fonts.Cff.Test.ends_of_contours`, `Fonts.Cff.Test.points_after_a_contour`, `Fonts.Cff.OperatorTest.arithmetic_of_charstrings`, `Fonts.Cff.Test.random_numbers`, `Fonts.Cff.OperatorTest.subroutines_of_charstrings`, `Fonts.Cff.OperatorTest.biases_of_subroutines`, `Fonts.Cff.Test.subroutines_of_a_private_dict`, `Fonts.Cff.Test.stems_before_a_mask`, `Fonts.Cff.Test.bits_for_no_stem`, `Fonts.Cff.OperatorTest.stems_and_counters`, `Fonts.Cff.OperatorTest.other_operators`, `Fonts.Cff.OperatorTest.accented_glyphs`, `Fonts.Cff.OperatorTest.operators_of_cff2`, `Fonts.Cff.Test.rectangle_of_the_standard`, `Fonts.Cff.Test.decimals`, `Fonts.Cff.Test.operators_that_are_twice`, `Fonts.Cff.Test.operators_that_cff2_does_not_have`, `Fonts.Cff.Test.operators_of_another_dict`, `Fonts.Cff.Test.ranges_of_glyphs`, `Fonts.Cff.OperatorTest.formats_of_fdselect`, `Fonts.Cff.Test.formats_of_charsets`, `Fonts.Cff.LimitTest.limits_of_the_standard`, `Fonts.Cff.LimitTest.longest_charstring`, `theorem Fonts.Cff.Index.read_keepsTheLimit`, with a wrong one in `theorem Fonts.Cff.Index.count_of_more_bytes_is_wrong`, `Fonts.Cff.FaultTest.most_numbers`, `Fonts.Cff.Test.font_dicts_that_are_not_there`, `Fonts.Cff.Test.matrices_of_font_dicts`, `Fonts.Cff.Test.matrices_of_top_dicts`, `Fonts.Cff.Test.matrices_of_both`, `Fonts.Cff.Test.products_of_matrices` and `theorem Fonts.Cff.FontMatrix.apply_after`, with a wrong one in `theorem Fonts.Cff.FontMatrix.before_is_wrong` (CFF); `TODO outlines_match_freetype` (the font corpus); as a path: `Fonts.PathTest.starts_of_contours`, `Fonts.PathTest.pairs_of_control_points`, `Fonts.PathTest.faults_of_contours`, `Fonts.PathTest.paths_of_outlines`, `Fonts.PathTest.contours_from_every_start`, `Fonts.PathTest.paths_of_glyphs`, `Fonts.PathTest.sizes_of_glyphs`, `Fonts.PathTest.flexes_at_a_size`, `theorem Fonts.curves_of_contour_closed`, `theorem Fonts.contour_of_quadratics`, `theorem Fonts.inside_of_path_with_contour`, `theorem Fonts.inside_of_contour_closed`, with wrong ones in `theorem Fonts.PathTest.from_the_first_point_is_wrong`, `theorem Fonts.PathTest.without_the_last_curve_is_wrong`, `theorem Fonts.PathTest.never_reading_is_wrong` and `theorem Fonts.PathTest.pairs_depend_on_the_start` | unit, proof, differential |
| FR3 | `Fonts.MetricsTest.named_instances`, `theorem Fonts.Rules.registered_tags_are_not_private`, `theorem Fonts.regionScalar_mem`, `theorem Fonts.regionScalar_default`, `theorem Fonts.regionScalar_peaks`, `theorem Fonts.regionScalar_isProduct`, `theorem Fonts.RegionAxisCoordinates.scalar_isInterpolation`, `theorem Fonts.IsInterpolation.unique`, `theorem Fonts.readScalar_computes`; for the default instance `theorem Fonts.bend_keepsSides`, `theorem Fonts.ItemVariations.delta_default`, `theorem Fonts.TrueType.Source.glyph_default`, `theorem Fonts.Cff.blend_default`, `theorem Fonts.Cff.scalars_default`; wrong ones: `theorem Fonts.smallestScalar_is_wrong`, `theorem Fonts.uncutScalar_is_wrong`, `theorem Fonts.full_scalar_is_wrong`, `theorem Fonts.empty_scalar_is_wrong`, `theorem Fonts.empty_region_scalar_is_wrong`, `theorem Fonts.unguarded_scalar_is_wrong`, `theorem Fonts.bend_out_of_order_is_wrong`, `theorem Fonts.VariationsTest.unguardedDelta_is_wrong`, `theorem Fonts.TrueType.Test.moved_glyph_is_wrong`, `theorem Fonts.Cff.swapped_blend_is_wrong`, `theorem Fonts.Cff.OperatorTest.unguardedScalars_is_wrong`; `Fonts.VariationsTest.scalar_of_the_standard`, `Fonts.VariationsTest.axes_and_named_instances`, `Fonts.VariationsTest.coordinates_of_an_instance`, `Fonts.avar_example_of_the_standard`, `Fonts.VariationsTest.roundings_to_2_14`, `Fonts.VariationsTest.roundings_of_avar`, `Fonts.VariationsTest.roundings_of_quotients`, `Fonts.VariationsTest.correspondences_out_of_order`, `Fonts.packed_deltas_of_the_standard`, `Fonts.VariationsTest.packed_points`, `Fonts.VariationsTest.rows_of_a_store`, `Fonts.VariationsTest.maps_to_rows`, `Fonts.VariationsTest.variations_of_control_values`, `Fonts.VariationsTest.advances_of_an_instance`, `Fonts.VariationsTest.values_of_an_instance`, `Fonts.VariationsTest.metrics_and_axes_agree`, `Fonts.TrueType.Test.deltas_of_the_standard`, `Fonts.TrueType.Test.runs_of_x_and_y`, `Fonts.TrueType.Test.points_that_are_named_twice`, `Fonts.TrueType.Test.deltas_without_points`, `Fonts.TrueType.Test.inferred_deltas`, `Fonts.TrueType.Test.inferred_deltas_of_contours`, `Fonts.TrueType.Test.triangles_instance`, `Fonts.TrueType.Test.phantom_points_of_composites`, `Fonts.TrueType.Test.vertical_phantom_points_of_composites`, `Fonts.TrueType.Test.variations_without_axes`, `Fonts.TrueType.Test.outlines_and_axes_agree`, `Fonts.Cff.Test.blended_outlines`, `Fonts.Cff.Test.lengths_of_stores`, `Fonts.Cff.Test.parts_of_the_store`; the names of styles: `Fonts.SaidTest.names_of_styles`, `Fonts.SaidTest.labels_that_touch`, `Fonts.SaidTest.names_of_several_axes`, `Fonts.SaidTest.places_of_styles`, `Fonts.SaidTest.boxes_of_an_instance`, `Fonts.SaidTest.wishes_of_an_instance`; `TODO variable_instances_match_freetype` | proof, unit, differential |
| FR4 | the pages' own tables and examples: `theorem Fonts.TrueType.Test.parts_of_rounding`, `theorem Fonts.TrueType.Test.example_of_super_rounding`, `theorem Fonts.TrueType.Test.examples_of_dropout_control`, `theorem Fonts.TrueType.Test.examples_of_numbers`, `theorem Fonts.TrueType.Test.examples_of_control`, `theorem Fonts.TrueType.Test.example_of_an_exception`; definitions, widths and points of the twilight zone: `theorem Fonts.TrueType.Test.the_end_of_a_definition`, `theorem Fonts.TrueType.Test.one_width_for_all`, `theorem Fonts.TrueType.Test.points_of_the_twilight_zone`; what stays from one program to the next: `theorem Fonts.TrueType.Test.sizes_of_programs`, `theorem Fonts.TrueType.Test.one_glyph_after_the_other`, `theorem Fonts.TrueType.Test.functions_of_another_size`; ClearType: `theorem Fonts.TrueType.Test.advances_with_cleartype`; what a font wants at a size, `Fonts.SaidTest.wishes_at_a_size`; the zones and stems of glyphs in CFF: `theorem Fonts.SaidTest.overshoots_of_zones`, `theorem Fonts.SaidTest.sizes_of_blue_scales`, `theorem Fonts.SaidTest.heights_and_widths_of_a_family`, `Fonts.SaidTest.stems_of_a_glyph`; `TODO hinted_outlines_match_freetype` (each interpreter version and mode); `TODO instruction_cases` (one for each instruction of Annex B) | proof, unit, differential |
| FR5 | vector colors: `Fonts.Colr.Test.colors_of_palettes`, `Fonts.Colr.Test.tables_without_palettes`, `Fonts.Colr.Test.colors_of_the_text`, `Fonts.Colr.Test.layers_of_version_0`, `Fonts.Colr.Test.colors_of_lines`, `Fonts.Colr.Test.stops_at_one_offset`, `Fonts.Colr.Test.linear_gradients`, `Fonts.Colr.Test.radial_gradients`, `Fonts.Colr.Test.sweep_gradients`, `Fonts.Colr.Test.gradients_in_fonts`, `Fonts.Colr.Test.transforms`, `Fonts.Colr.Test.composites`, `Fonts.Colr.Test.bounds`, `Fonts.Colr.Test.moves_of_paints`, `Fonts.Colr.Test.numbers_of_gradients`, `Fonts.Colr.Test.paints_of_an_instance`, `Fonts.Colr.Test.rows_of_deltas`, `Fonts.Colr.Test.boxes_of_an_instance`, `Fonts.Colr.Test.operators_of_alpha`, `Fonts.Colr.Test.modes_of_components`, `Fonts.Colr.Test.modes_of_hues`, `Fonts.Colr.Test.angles_and_roots`, `Fonts.Colr.Test.transfer_of_srgb`, `Fonts.Colr.Test.paints_that_are_wrong`, `Fonts.Colr.Test.glyphs_in_boxes`, `Fonts.Colr.Test.limits_of_graphs`; documents of SVG: `Fonts.Colr.Test.documents_of_glyphs`, `Fonts.Colr.Test.glyphs_with_documents`, `Fonts.Colr.Test.names_of_documents`, `Fonts.Colr.Test.palettes_for_backgrounds`; pictures and color bitmaps: `Fonts.SaidTest.strikes_of_pictures`, `Fonts.SaidTest.places_of_pictures`, `Fonts.SaidTest.corners_of_pictures`, `Fonts.SaidTest.pictures_of_other_glyphs`, `Fonts.SaidTest.color_bitmaps`; `TODO color_glyphs_match` (the color fonts of the corpus and HarfBuzz's paint tests) | differential |
| FR6 | sets and classes of glyphs: `theorem Fonts.Common.coverageIndex_isIndex`, `theorem Fonts.Common.classOf_isClass`, with wrong ones in `theorem Fonts.Common.index_from_one_is_wrong` and `theorem Fonts.Common.class_one_for_others_is_wrong`; `Fonts.GlyphsTest.indexes_of_glyphs`, `Fonts.GlyphsTest.tables_in_order`, `Fonts.GlyphsTest.classes_of_glyphs`; `suite fonts/shaping`; the pages about scripts, sentence by sentence: `Fonts.Script.Test.models_of_the_pages`, `Fonts.Script.Test.syllables_of_khmer`, `Fonts.Script.Test.half_forms` and the other cases of `Fonts/Script/PagesTest.lean`; choices of HarfBuzz: `Fonts.Layout.HarfBuzzTest.choices_for_devanagari`, `Fonts.Layout.HarfBuzzTest.forms_without_rules`, `Fonts.Layout.HarfBuzzTest.kerning_of_a_vertical_line` and the other cases of `Fonts/Layout/HarfBuzzTest.lean`; Apple's tables by the examples of its manual: `theorem Fonts.Apple.Test.ligatures_of_the_manual`, `theorem Fonts.Apple.Test.verbs_of_a_rearrangement`, `Fonts.Apple.Test.kerning_by_arrays` and the other cases of `Fonts/Apple/Test.lean`; what HarfBuzz does otherwise with them is in the cases of `suite fonts/shaping` for Apple's manual; fractions: `Fonts.Layout.HarfBuzzTest.parts_of_a_fraction`; a client without scripts: `Fonts.SaidTest.glyphs_without_a_script`; `TODO corpus_shaping_matches_harfbuzz` | proof, unit, conformance, differential |
| FR7 | `TODO suite wpt/css/css-fonts` (matching); `TODO matching_cases` | conformance, unit |
| FR8 | `Fonts.PathTest.coverage_of_a_glyph`; that the coverage of a path is between 0 and 1 and is the area inside it are theorems of spec 065 FR2, for every path; `TODO glyph_images_match_freetype` | unit, proof, differential |
| FR9 | `TODO xtask differential chromium --text` | differential |
| FR10 | `Fonts.Rules.Test.rules_nobody_can_ask`; faults of files and outlines, each with its words: `Fonts.FileTest.reads_beyond_the_end`, `Fonts.VariationsTest.versions_of_variations`, `Fonts.TrueType.Test.faults_of_locations`, `Fonts.TrueType.Test.faults_of_gvar`, `Fonts.TrueType.Test.faults_of_composites`, `Fonts.Cff.FaultTest.faults_of_tables`, `Fonts.Cff.FaultTest.faults_of_dicts`, `Fonts.Cff.FaultTest.faults_of_charstrings`, `Fonts.Cff.FaultTest.faults_of_glyphs`, `Fonts.TableTest.formats_that_are_refused`; limits of outlines: `Fonts.TrueType.Test.work_of_deltas`, `Fonts.TrueType.Test.work_of_glyphs`, `Fonts.TrueType.Test.lengths_of_coordinates`, `Fonts.VariationsTest.scalars_of_many_axes`, `Fonts.Cff.LimitTest.parts_and_limits`, `Fonts.Cff.LimitTest.lengths_of_numbers`, `Fonts.Cff.LimitTest.lengths_of_decimals`, `Fonts.Cff.LimitTest.sums_of_numbers`, `Fonts.Cff.LimitTest.lengths_of_masks`, `Fonts.Cff.OperatorTest.lengths_of_blended_numbers`; of what the program of the suites looks at: `Fonts.Run.WalkTest.parts_of_a_table`, `Fonts.Run.WalkTest.what_counts_as_a_part`, `Fonts.Run.WalkTest.points_of_a_glyph`, `Fonts.Run.WalkTest.work_of_font_dicts`, `Fonts.Run.WalkTest.lines_of_a_table`; `TODO every_fault_has_a_font` (of what is not written yet); `TODO every_limit_is_reached` (the same) | unit |
| FR11 | `TODO sanitizer_refusals_match` (OTS's good, bad and fuzzed fonts) | differential |
| FR12 | `suite fonts/woff`, `suite fonts/woff2`; WOFF 1.0: `Fonts.Woff.Test.one_comes_back`, `Fonts.Woff.Test.files_that_are_refused`, `Fonts.Woff.Test.ends_of_files`, `Fonts.Woff.Test.fonts_that_are_refused`; WOFF 2.0: `Fonts.Woff.Test.two_comes_back`, `Fonts.Woff.Test.glyphs_stay_short`, `Fonts.Woff.Test.overlaps_come_back`, `theorem Fonts.Woff.Test.flags_that_repeat`, `Fonts.Woff.Test.collection_comes_back`, `theorem Fonts.Woff.Test.numbers_of_several_lengths`; metadata: `Fonts.Woff.Test.metadata_of_a_font`, `Fonts.Woff.Test.languages_are_shortened`, `Fonts.Woff.Test.what_is_told`, `Fonts.Woff.Test.ends_of_lines`; `TODO suite wpt/css/WOFF2` | conformance, unit |
| FR13 | `Fonts.Run.AnswersTest.characters_and_mappings`, `Fonts.CharactersTest.glyphs_of_characters`, `Fonts.CharactersTest.glyphs_of_all_characters`, `Fonts.CharactersTest.mapping_of_unicode`, `Fonts.CharactersTest.glyphs_with_selectors`, `Fonts.CharactersTest.names_of_glyphs`, `Fonts.CharactersTest.glyph_with_a_name`; `TODO cmap_formats_match_harfbuzz`; `theorem Fonts.cmap4_search_is_lookup` | unit, differential, proof |
| FR14 | `Fonts.Run.AnswersTest.metrics_of_a_font`, `Fonts.MetricsTest.lines_of_a_font`, `Fonts.MetricsTest.values_that_vary`, `theorem Fonts.MetricsTest.scripts_and_strokes`, `theorem Fonts.MetricsTest.mean_widths`, `theorem Fonts.MetricsTest.classes_of_axes`, `theorem Fonts.MetricsTest.classes_of_families`, `theorem Fonts.MetricsTest.bits_of_fields`, `theorem Fonts.MetricsTest.documents`, `theorem Fonts.MetricsTest.sizes_of_a_font`, `theorem Fonts.MetricsTest.numbers_for_printers`, `Fonts.FileTest.metrics_of_glyphs`, `Fonts.FileTest.vertical_origins`, `Fonts.FileTest.vertical_header_of_the_standard`, `Fonts.VariationsTest.advances_of_an_instance`, `Fonts.VariationsTest.values_of_an_instance`; the boxes of ideographs and the heights of a size: `Fonts.SaidTest.boxes_of_ideographs`, `Fonts.SaidTest.fonts_of_east_asia`, `Fonts.SaidTest.boxes_of_ink`, `Fonts.SaidTest.heights_of_a_size`; `TODO font_metrics_match_browsers` | unit, differential |
| FR15 | `TODO feature_precedence_cases`; `TODO suite wpt/css/css-fonts` | unit, conformance |
| FR16 | `TODO clusters_match_harfbuzz`; `TODO script_runs_match_browsers` | differential |
| FR17 | `TODO suite wpt/css/css-writing-modes` | conformance |
| FR18 | `TODO math_table_matches_harfbuzz`; `TODO suite wpt/mathml` | differential, conformance |
| FR19 | `TODO suite wpt/css/css-font-loading` | conformance |
| FR20 | `TODO synthesized_styles_match` | differential |
| FR21 | `Fonts.SaidTest.formats_of_bitmaps`, `Fonts.SaidTest.bits_of_pixels`, `Fonts.SaidTest.directions_of_bitmaps`, `Fonts.SaidTest.bitmaps_of_components`, `Fonts.SaidTest.sizes_of_bitmaps`; `xtask differential fonts/bitmaps`, which asks FreeType and skrifa, with `wrong_bitmaps_are_refused` | unit, differential |
| FR22 | `TODO profiles_name_their_libraries` | unit |
| FR23 | `suite fonts/structures` (every structure of the pages, row by row, and every address that a comment cites), `suite fonts/values` (every table of masks and of other numbers with a meaning), `suite fonts/examples`; `a_build_needs_no_pages`, `a_page_prints_back`, `a_page_that_is_not_itself_is_found`, `a_line_prints_back`, `links_and_captions`, `a_page_gives_its_tables`, `a_page_gives_its_structures`, `a_page_gives_its_values`, `captions_are_all_different`, `an_example_is_read`, `a_wrong_row_fails`, `a_wrong_example_fails`; `pages_become_lean`, `what_is_not_said_is_refused`, `pages_give_rows`, `offsets_say_where_they_lead`, `versions_are_numbers`, `prose_is_read`, `taken_rows_are_read`, `what_the_rows_can_not_say_is_refused`, `notes_become_lean`, `a_slip_in_the_notes_is_found` (the generator) | conformance, unit |
| FR24 | `Fonts.Run.AnswersTest.glyphs_of_a_font`, `Fonts.TrueType.Test.triangles_outlines`, `Fonts.TrueType.Test.triangles_instance`, `Fonts.Cff.Test.charstrings_outlines`, `Fonts.Cff.Test.blended_outlines` (small fonts, computed by the kernel); `TODO small_fonts_in_the_kernel` for shaping and masks | unit |
| FR25 | the examples of the text: `theorem Fonts.Incremental.Test.templates_of_the_text`, `Fonts.Incremental.Test.sets_of_the_text`, `Fonts.Incremental.Test.intersections_of_the_text`, `Fonts.Incremental.Test.the_first_round_of_the_example`; maps: `Fonts.Incremental.Test.sets_come_back`, `theorem Fonts.Incremental.BitSet.decode_encode`, `Fonts.Incremental.Test.maps_come_back`, `Fonts.Incremental.Test.names_of_patches`, `Fonts.Incremental.Test.maps_that_are_refused`, `Fonts.Incremental.Test.a_broken_map_alone`, `Fonts.Incremental.Test.children_and_groups`, `Fonts.Incremental.Test.groups_of_children`; patches: `Fonts.Incremental.Test.a_font_is_brought_up`, `Fonts.Incremental.Test.patches_that_fail`, `Fonts.Incremental.Test.tables_are_patched`, `Fonts.Incremental.Test.orders_of_patches`, `Fonts.Incremental.Test.what_can_be_shown`; `Fonts.Incremental.Test.halves_of_numbers_below_0`, `Fonts.Incremental.Test.what_is_larger`; `suite fonts/ift`; `xtask differential fonts/ift` (Chromium's client) | conformance, differential, unit |

## The shape in Lean

What other parts of the project code against. The library is `Fonts`, in `subprojects/fonts/lean/Fonts/`; it imports `Unicode`, `Compression` and `Raster`. Names can still move until they are on `main`; what they mean does not.

```lean
inductive Fault where                          -- why something can not be read (FR10, Annex G)
  | broken (why : String)                      -- the font breaks a rule of its format, and what breaks it has no meaning
  | unsupported (what : String)                -- a part of the standard that is not written yet, with its section
  | limit (which : String)                     -- a named limit that the font goes beyond
abbrev Read := Except Fault

structure Font                                 -- a font of a file, its tables found and not yet read
def Font.ofFile (data : ByteArray) (index : Nat := 0) : Read Font
def Font.load (p : Profile) (data : ByteArray) : Read Font    -- WOFF and WOFF2 too, and the profile's sanitizer

abbrev Coordinates := Array Int                -- an instance, one number in 1/16384 for each axis
def Font.instance (f : Font) (values : List (Tag × Int)) : Read Coordinates    -- each value in 1/65536, as `fvar` has them

def Font.glyphOf (p : Profile) (f : Font) (c : Char) (selector : Option Char := none) : Option Nat

structure Outline (α : Type)                   -- points of kind on, quadratic or cubic, and the ends of the contours
structure OutlineOptions                       -- the size, for what depends on one; the numbers of `random`; the limits
def Font.outline (f : Font) (at_ : Coordinates) (glyph : Nat) (options : OutlineOptions := {}) :
    Read (Outline Rat)                         -- in units, y up, exact
def Font.path (f : Font) (at_ : Coordinates) (glyph : Nat) (pixelsPerEm : Rat) : Read Raster.Path  -- in pixels, y down
def Font.paint (f : Font) (at_ : Coordinates) (glyph : Nat) (palette : Palette) : Read (Option Raster.Paint)

structure Metrics                              -- FR14, in units and as the profile rounds them at a size
def Font.metrics (p : Profile) (f : Font) (at_ : Coordinates) (size : Rat) : Read Metrics

structure Run                                  -- text, the text around it, font, instance, size, script, language,
                                               -- direction, and features with the characters each is for
structure Placed where
  glyph : Nat
  cluster : Nat                                -- the first character it stands for, counted in the run
  xAdvance : Rat
  yAdvance : Rat
  xOffset : Rat
  yOffset : Rat
  safeToBreak : Bool                           -- a line can be broken before it without shaping again
def shape (p : Profile) (r : Run) : Read (Array Placed)

structure Mask                                 -- left, top, width, height, one byte for each pixel or three for LCD
def glyphMask (p : Profile) (f : Font) (at_ : Coordinates) (glyph : Nat) (size : Rat) (subpixel : Rat × Rat) : Read Mask

def runsOf (p : Profile) (faces : FontList) (text : String) (style : FontStyle) : List Run      -- FR7 and FR16
```

What a reference library does is in a namespace of its own (`Fonts.FreeType`, `Fonts.HarfBuzz`, `Fonts.Skrifa`, `Fonts.Ots`), with the license it was taken under (spec 003 FR14); a `Profile` names the functions it uses.

## Annex A — Tables

"All" profiles are the browsers of Annex I. A table's versions and formats are those of OpenType 1.9.1.

| Tables | What is read | By |
|---|---|---|
| `head`, `maxp` (0.5, 1.0), `hhea`, `hmtx`, `vhea` (1.0, 1.1), `vmtx`, `VORG`, `OS/2` (0 to 5), `post` (1, 2, 2.5, 3), `name` (0, 1) | all | all |
| `cmap` (0, 2, 4, 6, 8, 10, 12, 13, 14) | all | all |
| `glyf`, `loca` | all | all |
| `cvt `, `fpgm`, `prep`, `gasp`, `hdmx`, `LTSH`, `VDMX` | the first four: all. `hdmx`: FreeType's widths for hinted glyphs. `LTSH` and `VDMX`: only what the sanitizer checks | hinting profiles |
| `CFF ` (Adobe #5176), `CFF2` | all | all |
| `fvar`, `avar` (1), `gvar`, `cvar`, `HVAR`, `VVAR`, `MVAR`, `STAT` | all | all |
| `GDEF` (1.0, 1.2, 1.3), `GSUB` and `GPOS` (1.0, 1.1), `BASE` (1.0, 1.1) | all | all |
| `kern` (0, and Apple's 1) | formats 0 to 3 | all |
| `MATH` | all | all |
| `COLR` (0, 1), `CPAL` (0, 1), `sbix`, `CBDT` (17, 18, 19 and the older formats), `CBLC` (index formats 1 to 5), `SVG ` | all | per profile (Annex E) |
| `EBDT` (1, 2, 5 to 9), `EBLC`, `EBSC` | all | FR21 |
| `morx`, `mort`, `kerx`, `ankr`, `trak`, `feat`, `ltag`, `bsln`, `lcar`, `opbd`, `just` (Apple's manual) | all | HarfBuzz reads the first seven; Apple's systems all |
| `Silf`, `Glat`, `Gloc`, `Feat`, `Sill` (Graphite) | all | Firefox |
| `meta` | tags `dlng` and `slng` | matching, where a profile uses it |
| `JSTF` | read and sanitized, never applied by HarfBuzz | none |
| `DSIG`, `MERG`, `PCLT` | all; no browser of Annex I uses them for text on a page | none |
| Apple's `acnt`, `bdat`, `bhed`, `bloc`, `fdsc`, `fmtx`, `fond`, `hvgl`, `hvpm`, `prop`, `xref`, `Zapf` | not read: no browser of Annex I uses them for text on a page | none |

## Annex B — TrueType instructions

Every opcode from 0x00 to 0xFF has a meaning, and each is a test case.

| Group | Instructions |
|---|---|
| Pushing | `NPUSHB` 0x40, `NPUSHW` 0x41, `PUSHB` 0xB0–0xB7, `PUSHW` 0xB8–0xBF |
| Storage, control values | `RS` 0x43, `WS` 0x42, `WCVTP` 0x44, `WCVTF` 0x70, `RCVT` 0x45 |
| Vectors | `SVTCA` 0x00–0x01, `SPVTCA` 0x02–0x03, `SFVTCA` 0x04–0x05, `SPVTL` 0x06–0x07, `SFVTL` 0x08–0x09, `SFVTPV` 0x0E, `SDPVTL` 0x86–0x87, `SPVFS` 0x0A, `SFVFS` 0x0B, `GPV` 0x0C, `GFV` 0x0D |
| Reference points, zones, loop | `SRP0`–`SRP2` 0x10–0x12, `SZP0`–`SZP2` 0x13–0x15, `SZPS` 0x16, `SLOOP` 0x17 |
| Rounding | `RTG` 0x18, `RTHG` 0x19, `RTDG` 0x3D, `RDTG` 0x7D, `RUTG` 0x7C, `ROFF` 0x7A, `SROUND` 0x76, `S45ROUND` 0x77, `ROUND` 0x68–0x6B, `NROUND` 0x6C–0x6F |
| Other state | `SMD` 0x1A, `INSTCTRL` 0x8E, `SCANCTRL` 0x85, `SCANTYPE` 0x8D, `SCVTCI` 0x1D, `SSWCI` 0x1E, `SSW` 0x1F, `FLIPON` 0x4D, `FLIPOFF` 0x4E, `SANGW` 0x7E, `SDB` 0x5E, `SDS` 0x5F |
| Reading and writing coordinates | `GC` 0x46–0x47, `SCFS` 0x48, `MD` 0x49–0x4A, `MPPEM` 0x4B, `MPS` 0x4C |
| Moving points | `FLIPPT` 0x80, `FLIPRGON` 0x81, `FLIPRGOFF` 0x82, `SHP` 0x32–0x33, `SHC` 0x34–0x35, `SHZ` 0x36–0x37, `SHPIX` 0x38, `MSIRP` 0x3A–0x3B, `MDAP` 0x2E–0x2F, `MIAP` 0x3E–0x3F, `MDRP` 0xC0–0xDF, `MIRP` 0xE0–0xFF, `ALIGNRP` 0x3C, `AA` 0x7F, `ISECT` 0x0F, `ALIGNPTS` 0x27, `IP` 0x39, `UTP` 0x29, `IUP` 0x30–0x31 |
| Exceptions | `DELTAP1`–`DELTAP3` 0x5D, 0x71, 0x72, `DELTAC1`–`DELTAC3` 0x73–0x75 |
| Stack | `DUP` 0x20, `POP` 0x21, `CLEAR` 0x22, `SWAP` 0x23, `DEPTH` 0x24, `CINDEX` 0x25, `MINDEX` 0x26, `ROLL` 0x8A |
| Control | `IF` 0x58, `ELSE` 0x1B, `EIF` 0x59, `JROT` 0x78, `JMPR` 0x1C, `JROF` 0x79 |
| Logic | `LT` 0x50, `LTEQ` 0x51, `GT` 0x52, `GTEQ` 0x53, `EQ` 0x54, `NEQ` 0x55, `ODD` 0x56, `EVEN` 0x57, `AND` 0x5A, `OR` 0x5B, `NOT` 0x5C |
| Arithmetic | `ADD` 0x60, `SUB` 0x61, `DIV` 0x62, `MUL` 0x63, `ABS` 0x64, `NEG` 0x65, `FLOOR` 0x66, `CEILING` 0x67, `MAX` 0x8B, `MIN` 0x8C |
| Functions | `FDEF` 0x2C, `ENDF` 0x2D, `CALL` 0x2B, `LOOPCALL` 0x2A, `IDEF` 0x89 |
| Questions | `GETINFO` 0x88 with selector bits 0 to 12, `GETVARIATION` 0x91, `DEBUG` 0x4F |
| No instruction | the rest: an `IDEF` can define them; without one a program stops with a fault. FreeType also knows Apple's 0x92 |

- The graphics state: `auto_flip`, `control_value_cut_in`, `delta_base`, `delta_shift`, the projection, dual projection and freedom vectors, `instruct_control`, `loop`, `minimum_distance`, `round_state` with its period, phase and threshold, `rp0` to `rp2`, `scan_control` and `scan_type`, `single_width_cut_in`, `single_width_value`, `zp0` to `zp2`. `prep` changes the defaults of the glyph programs, as "Graphics State Summary" says; `INSTCTRL` can turn glyph programs off, or reset the defaults.
- FreeType's version 40 (`ttinterp.h` describes it): unless a font asks for native ClearType with `INSTCTRL` selector 3, no point moves horizontally; no point moves after both `IUP`s; `SHPIX` and `DELTAP` act only on a composite glyph's vertical positions and on points that were moved vertically before; the flip instructions stop after both `IUP`s; `hdmx` and changes of the phantom points are ignored, so that advances are only rounded. In monochrome mode and for fonts that cannot do without their instructions it is version 35.
- FreeType's list of fonts that cannot do without their instructions ("tricky" fonts, by name and by checksums of three tables) is data of the profile.

## Annex C — OpenType Layout

- **Common.** `ScriptList`, `Script`, `LangSys` with required features, `FeatureList` with feature parameters (`size`, `ss01` to `ss20`, `cv01` to `cv99`), `LookupList`, coverage formats 1 and 2, class definition formats 1 and 2, sequence contexts and chained sequence contexts formats 1 to 3 with nested lookups, `Device` tables with delta formats 1 to 3 and `VariationIndex` tables, `FeatureVariations` with condition format 1.
- **Lookup flags.** `RIGHT_TO_LEFT` 0x0001, `IGNORE_BASE_GLYPHS` 0x0002, `IGNORE_LIGATURES` 0x0004, `IGNORE_MARKS` 0x0008, `USE_MARK_FILTERING_SET` 0x0010, `MARK_ATTACHMENT_CLASS_FILTER` 0xFF00, with the precedence that chapter 2 gives them.
- **`GSUB`.** 1 single (formats 1, 2), 2 multiple, 3 alternate, 4 ligature, 5 context, 6 chained context, 7 extension, 8 reverse chaining single.
- **`GPOS`.** 1 single (1, 2), 2 pair (1, 2), 3 cursive, 4 mark to base, 5 mark to ligature, 6 mark to mark, 7 context, 8 chained context, 9 extension; anchor formats 1 to 3 (format 2 uses a hinted point), value records with all eight fields.
- **`GDEF`.** glyph classes, attachment points, ligature carets formats 1 to 3, mark attachment classes, mark glyph sets, the item variation store. A font without `GDEF`, or with one that HarfBuzz's list calls broken, gets classes from its characters.
- **`BASE`.** horizontal and vertical axes, base values and min-max values with their coordinate formats 1 to 3, by script and language.
- **`kern` and `kerx`.** formats 0 to 3, and 0, 1, 2, 4 and 6; cross-stream and vertical kerning, tuples, state machines.
- **`morx` and `mort`.** the five subtable types (rearrangement, contextual, ligature, non-contextual, insertion), the lookup table formats 0, 2, 4, 6, 8 and 10, feature flags by `feat`, `ltag`.
- **Order.** Which lookups run, in which order and over which glyphs is part of the contract: features are sorted into the stages of the script model, lookups run in the order of their index within a stage, each over all glyphs, and a glyph's mask says whether a feature applies to it.

## Annex D — Script models

HarfBuzz's choice of a model by script and by the font's script tag is the browsers' (`hb_ot_shaper_categorize`). A font that has only `DFLT` or `latn` for a script gets the default model for it, except for Arabic, Hebrew, Hangul, Khmer, Lao and Thai, which have their models always. Vertical Arabic and Syriac text has the default model.

| Model | Scripts | Documents |
|---|---|---|
| Default | every script not named below | Microsoft: standard scripts. Shaping documents: default, normalization, emoji |
| Arabic | Arabic, Syriac (horizontal text) | Microsoft: Arabic, Syriac. Shaping documents: general Arabic, Arabic, Syriac |
| Hebrew | Hebrew | Microsoft and shaping documents: Hebrew |
| Hangul | Hangul | the same: Hangul |
| Thai | Thai, Lao | the same: Thai, Lao |
| Indic | Bengali, Devanagari, Gujarati, Gurmukhi, Kannada, Malayalam, Oriya, Tamil, Telugu, with the old tags (`deva`) and the new ones (`dev2`) | the same, one for each script, and "general Indic" |
| Khmer | Khmer | the same: Khmer |
| Myanmar | Myanmar with the tag `mym2`; the font encoding Zawgyi has a model of its own | the same: Myanmar |
| Universal | the Indic scripts with a third-version tag (`dev3`), Tibetan, Mongolian, Sinhala, N'Ko, Javanese, Balinese and the others of HarfBuzz's list: 91 scripts, up to those of Unicode 18 | Microsoft: Universal Shaping Engine. Shaping documents: Mongolian, N'Ko, Sinhala, Tibetan, USE |

Each model gives: how characters are normalized (and which are never composed), the syllable grammar, the reordering before and after substitution, the features in their stages with their masks, the place of a dotted circle, what happens to joiners, and how marks without attachment are placed. Beside them: invisible characters (default ignorables), spaces of other widths made from the space glyph, hyphens and other characters that stand in for missing ones, variation selectors, fractions (`frac`, `numr`, `dnom` around U+2044), `rand`, glyphs that are stretched over a word (`stch`), and the vowel constraints that keep look-alike sequences apart.

Script and language tags: OpenType's registry with HarfBuzz's mapping from ISO 15924 and BCP 47, for tags with several versions the newest that the font has, `DFLT`, `dflt` and `latn` in this order when there is none, and `font-language-override`.

## Annex E — Color and bitmap formats

- **`COLR` version 0**: base glyphs and layers; palette entry 0xFFFF is the text's color.
- **`COLR` version 1**: base glyph and layer lists, clip lists (boxes of formats 1 and 2), color lines with extend modes pad, repeat and reflect, variable forms through a delta-set index map, and the paints: 1 layers, 2–3 solid, 4–5 linear gradient, 6–7 radial gradient, 8–9 sweep gradient, 10 glyph, 11 COLR glyph, 12–13 transform, 14–15 translate, 16–23 scale (about a center, uniform), 24–27 rotate, 28–31 skew, 32 composite. The even formats of a pair are fixed, the odd ones variable.
- **Composite modes**: clear, source, destination, source over, destination over, source in, destination in, source out, destination out, source atop, destination atop, xor, plus, screen, overlay, darken, lighten, color dodge, color burn, hard light, soft light, difference, exclusion, multiply, hue, saturation, color, luminosity.
- **`CPAL`**: versions 0 and 1, palette types (usable on light or dark), names of palettes and entries.
- **`sbix`**: strikes by pixels per em and resolution, origins, and the kinds `png `, `jpg `, `tiff`, `dupe`; `flags` bit 1 draws the outline too.
- **`CBDT`**: formats 17 (small metrics), 18 (big metrics) and 19 (metrics in `CBLC`) with PNG data; bitmap formats 1, 2, 5, 6, 7, 8 and 9 for `EBDT`, with 1, 2, 4 and 8 bits for each pixel; the five index formats.
- **`SVG `**: documents for ranges of glyphs, plain or compressed with gzip, `glyph<id>` elements, `context-fill`, `context-stroke` and palette variables, in secure static mode.

## Annex F — Variation mechanisms

| Mechanism | What it changes | What the standard leaves open |
|---|---|---|
| `fvar` | axes, named instances | how two axes with one tag are set |
| `avar` | normalized coordinates | how a quotient in 16.16 is rounded |
| Tuple variation store (`gvar`, `cvar`): shared, embedded and intermediate tuples, shared and private point numbers, packed deltas | points, components, phantom points, control values | whether the sum is rounded before scaling |
| Inferred deltas | points without a delta | — |
| Item variation store: regions, word and long deltas, `DeltaSetIndexMap` formats 0 and 1 | advances, bearings, origins, font-wide values, anchors, value records, carets, baselines, paints | an index beyond the end of the store |
| CFF2 `blend`, `vsindex` | charstring operands, blue zones, stems | — |
| `FeatureVariations` | which lookups a feature has | — |
| `STAT` | names of instances, for matching and tools | — |
| `opsz` | the optical size, from CSS's font size | the unit: CSS says a CSS pixel |

## Annex G — Faults and limits

Faults, by what happens:

- **The font is refused**: no `sfnt` version it knows, a directory that reaches beyond the file, no `head`, `maxp`, `cmap` (web fonts), or outlines or bitmaps; `unitsPerEm` out of range; a WOFF or WOFF2 file that breaks a condition of its standard; what the sanitizer refuses.
- **The table is ignored**: a major version that is not known, an offset beyond the end, arrays that are too long, an axis count that is not `fvar`'s, an order that the standard asks for and that is not there.
- **The glyph is empty or missing**: `loca` offsets out of order or beyond `glyf`, a charstring or a glyph description that ends early, components nested too deep or in a cycle, an instruction that is a fault (the profile says whether the unhinted outline is drawn then).
- **The operation has no effect**: a lookup of an unknown type or format, a coverage index beyond its array, a class beyond the last, a nested lookup beyond the limit, a paint in a cycle.

The exact answer has one rule for them: what breaks a rule of the format and still has one meaning is read, and what has none is a fault `broken`, whose words say why. A table whose major version is not known is the fault `version`; as OpenType says, it counts as missing where a font can do without it (`otff#table-version-numbers`). A part of the standard that is not written yet is `unsupported`, with its section, and a limit is `limit`, with its name. Neither is ever taken for a broken font.

Limits, with the values of the profiles that have them. Those of the exact answer that are no rule of the standard are parameters:

| Limit | Standard | Exact | FreeType 2.15.0 | HarfBuzz 15.2.0 |
|---|---|---|---|---|
| Composite glyphs inside of each other | `maxp.maxComponentDepth` | 100, and no glyph inside of itself | 100, and no glyph inside of itself | 64 |
| Points of a glyph | `maxp.maxPoints`, `maxCompositePoints` | — | — | 200,000 |
| Work for a TrueType glyph: numbers that are read and computed | — | 10,000,000 | — | — |
| Charstring subroutines inside of each other | 10 | 10 | 16 | 10 |
| Charstring operand stack | 48; CFF2 513 | the same | the same | 513 |
| Charstring operators | — | 1,000,000, with the numbers; and as many bytes of masks | 20,000,000 | 200,000 |
| Bits of a number, its numerator and its denominator together; digits and exponent of a decimal one | CFF2 leaves the precision to the implementation | 1,024 | 16.16, in 32 bits | a binary64 |
| Instructions of one program | — | — | 1,000,000 | — |
| Backward jumps, and loops of `LOOPCALL` | — | — | with points: max(50, 10 × points) + max(50, control values / 10); without: 300 + 22 × control values; never more than 100 × glyphs | — |
| Instruction stack | `maxp.maxStackElements` | — | half as many more, at least 128 more | — |
| Calls inside of each other | — | — | 32 | — |
| Twilight points | `maxp.maxTwilightPoints` | — | that and 4, at most max(30, 2 × (points + control values)) | — |
| Lookups inside of each other | — | — | — | 64 |
| Glyphs of a context | — | — | — | 64 |
| Characters of a syllable | — | — | — | 64 |
| Glyphs that a run can grow to | — | — | — | max(65,536, 512 × its length) |
| Operations on a run | — | — | — | max(524,288, 65,536 × its length) |
| Paints inside of each other | — | — | — | 64 |

The program that answers the suites goes through whole tables, and has a limit of its own for that, which a request can change: 3,000,000 parts of a table (`Fonts.Run.mostParts`). A font of 80 bytes can have billions, and the largest table of the font corpus has 1.2 million. What takes long and has no number of its own counts, too: each point of a glyph, and for each Font DICT its bytes and the axes of its regions.

## Annex H — Conformance suites

Each at the version that `external.toml` pins; the counts are those of Dec 28 2026.

| Suite | Path | Size | For |
|---|---|---|---|
| HarfBuzz, its own | `test/shape/data/in-house/tests/*.tests` | 97 files, 5,835 lines | FR6 |
| HarfBuzz, Adobe's OpenType tests | `test/shape/data/aots/tests/*.tests` | 128 files, 276 lines | FR6 (every lookup type) |
| HarfBuzz, Unicode's text rendering tests | `test/shape/data/text-rendering-tests/tests/*.tests` | 94 files, 753 lines | FR3, FR6 |
| Unicode text rendering tests | `testcases/*.html`, `fonts/` | the same cases as SVG images | FR2, FR3, FR6 |
| HarfBuzz, paints | `test/api/results-paint/`, `test/api/data-paint/` | | FR5 |
| HarfBuzz, subsets | `test/subset/data/fonts/` | fonts of every table version | FR1, FR3 |
| OTS | `tests/fonts/good`, `tests/fonts/bad`, `tests/fonts/fuzzing` | 114, 113 and 199 fonts | FR10, FR11 |
| WOFF2 | WPT `css/WOFF2` | 909 files | FR12 |
| WPT fonts | WPT `css/css-fonts` (with `variations`, `matching`, `font-display`, `parsing`), `css/css-font-loading` | 2,539 and 55 files | FR7, FR15, FR19, FR20 |
| WPT text | WPT `css/css-text` (with `shaping`, `letter-spacing`, `word-spacing`, `i18n`, `boundary-shaping`, `text-spacing-trim`), `css/css-writing-modes` | 3,236 and 2,082 files | FR6, FR16, FR17 |
| WPT mathematics | WPT `mathml`, with the fonts of `fonts/math` | 928 and 81 files | FR18 |
| WPT canvas text | WPT `html/canvas/element/text`, `html/canvas/offscreen/text`, `svg/text` | 171, 286 and 252 files | FR14, FR16 |
| FreeType | its library, on the font corpus and the fonts above | every glyph, at many sizes, modes and instances | FR2, FR3, FR4, FR8, FR21 |

## Annex I — What each profile pins

Read in the sources of each version on Dec 28 2026.

| | Chromium 159.0.8154.112, Linux | Firefox 162.0.2, Linux | WebKit 27.2 (Playwright 2413), Linux |
|---|---|---|---|
| Sanitizer | OTS 46bea987; unchecked: `CBDT`, `CBLC`, `COLR`, `CPAL`, `CFF2`, `sbix`, `STAT`, `avar`, `BASE`, `cvar`, `fvar`, `gvar`, `HVAR`, `MVAR`, `VVAR`, `GDEF`, `GPOS`, `GSUB` | OTS 869841bc; layout tables unchecked in releases, variation tables checked, `SVG ` and `BASE` unchecked, `CBDT` and `CBLC` dropped | none; WOFF by its own reader, WOFF2 by Google's library |
| Outlines and hinting | skrifa 0.49.0, through Skia; TrueType instructions if the font has an `fpgm` or `prep` program, else the automatic hinter; CFF fonts always by their own hinter | the system's FreeType (`libfreetype.so.6`; the copy in its sources is for Android) | the system's FreeType, through Skia |
| FreeType's build | its own is not used to draw pages | the system's | the system's |
| Hint style | from fontconfig; none when the device scale is above 1. Glyphs have positions between pixels unless hinting is full | from fontconfig: none, light (`FT_LOAD_TARGET_LIGHT`), full with the display's LCD order, or full; no bitmaps unless the pattern allows them | light, unless it follows the system's settings |
| Pixels | Skia's scan converter on paths; four positions between pixels; gamma 1.2 and contrast 0.2; Skia's own LCD filter | FreeType's rasterizers; four positions between pixels, by WebRender; the LCD rendering of the system's FreeType; gamma only when set | FreeType's rasterizers called by Skia, and Skia's gamma and contrast |
| Shaping | HarfBuzz 316e8022 (its Rust port is behind a test flag) | HarfBuzz 15.1.0, its own; Graphite 1.3.15 for fonts that have its tables | the system's HarfBuzz |
| Color | `COLR` 0 and 1, `CBDT`, `sbix` by skrifa, `SVG ` no | `COLR` 0 and 1 by its own code, `SVG ` yes, bitmaps only in the system's fonts, by FreeType | what the system's FreeType and Skia give |

What comes from the operating system is pinned by the comparison: it runs Firefox and WebKit with the FreeType, and WebKit with the HarfBuzz, of `external.toml`, which their loaders take from the library path. So one version of FreeType stands behind both profiles, and a user who checks for another system names another version (spec 003 FR12).

Other platforms: on macOS, web fonts go to CoreText except the kinds each browser sends to its own library, and on Windows to DirectWrite; both are closed engines, compared with only. The profile `test262` (spec 012) has no fonts.

## Not in this spec yet

- **ISO/IEC 14496-22, fifth edition** (July 2026): `VARC`, `avar` 2, more than 65,535 glyphs (`GLYF`, `LOCA`, `MAXP`, `HMTX`, `VMTX`, `GVAR`, `DMAP` and wide forms of the layout tables), cubic curves in `glyf`, and more conditions for `FeatureVariations`. FreeType, HarfBuzz, skrifa and so the browsers read some of it. ISO sells the text; when a page's font needs one of these tables, its authors' public proposals are transcribed, and DIFFERENCES.md says so (coordinator's decision, Dec 28 2026).
- **Type 1 fonts**, and `.dfont`, `.eot` and SVG fonts: no browser of Annex I loads them on a page.

## Decision log

### DEC-1 — The whole stack, a TrueType rasterizer included

vjeux, Dec 28 2026, 11:47 Paris: "Please add all of them to the plan, even a ttf font rasterizer. I want to have the entire stack formalized in lean so we can check browsers against it". Spec 022 had text measured from metrics and complex shaping stopping as unsupported; text now comes from the font files themselves, through to pixels. Coordinator's decision on the split, Dec 28 2026.

### DEC-2 — Exact coverage, and each engine's coverage

No standard says how an outline becomes pixels: rasterizers differ in how they approximate coverage, in their gamma and in their subpixel rules. The exact coverage is the mathematical answer, about which theorems can be proved; each engine profile adds its engine's rasterizer, so that a browser's glyphs can be compared bit for bit when its rasterizer is known, and within a tolerance when it is closed. Coordinator's decision, Dec 28 2026.

### DEC-3 — Shaping transcribed, HarfBuzz as the reference to compare with

Shaping is transcribed from OpenType and the script shaping models, which answers spec 022's question about complex scripts. HarfBuzz shapes text in Chromium and Firefox, and in WebKit outside Apple's systems, so its output is the reference the transcription is compared with; where HarfBuzz and the documents disagree, the browser profiles follow what the browsers do and the difference is recorded (spec 002 FR1). Coordinator's decision, Dec 28 2026.

### DEC-4 — Exhaustive

vjeux, Dec 28 2026: "Please make sure that all the specs you are writing are complete and comprehensive. I don't want any shortcuts. Be exhaustive and take all the time you need." FR10 to FR24 and the annexes name what the first version of this spec left out or left vague: every table, instruction, lookup, script model, color format and variation mechanism, the faults and limits, the suites with their paths, what each browser pins, and the interface.

### DEC-5 — The system's fonts, and who owns `FontFace`

The fonts a profile's operating system offers (FR7's fallback lists depend on them) are the list of the image each pinned browser's comparison runs in, kept as data in that profile, and a user MAY give another list for a check of their own. `FontFace` and `FontFaceSet` are bound in spec 020's environment, which owns every binding; what they do (loading, `font-display`, the states of FR19) stays here, and spec 022 redraws text when a font arrives. The fonts lane's recommendation on both of its open questions; coordinator's decision, Dec 28 2026.
