# The smallest side bearing at the bottom, for the one at the top

**Clause**: OpenType 1.9.1, `vhea`, "Overview", the second sentence that asks for something.

**What the text says.**

> The advance height and top sidebearing values in the vertical metrics table must correspond with the maximum advance height and minimum bottom sidebearing values in the vertical header table.

**The problem.** The top side bearings of `vmtx` would have to agree with the field `minBottomSideBearing` of `vhea`. They say nothing about it: a side bearing at the bottom is the advance less the one at the top and less the height of the glyph.

**What can be meant.** `minTopSideBearing`. The table of the header has it as "the minimum top sidebearing measurement found in the font", which "must be consistent with the entries in the vertical metrics table", and `hhea` has the same pair for the left side.

**What the transcription does.** The rule `vhea#overview/7` of `Fonts.Rules.ofOthers` compares the smallest top side bearing of the glyphs that have an outline with `minTopSideBearing`.

**What engines do.** Neither FreeType 2.15.0 nor skrifa 0.49.0 looks at the field for a line or a glyph. HarfBuzz 15.2.0 writes it when it cuts a font down, as the smallest top side bearing (read in `src/hb-ot-hmtx-table.hh`, `minLeadingBearing`).

**Known elsewhere.** The issues of Microsoft's repository with these pages were not looked at yet.
