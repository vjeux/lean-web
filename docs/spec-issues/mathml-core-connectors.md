# The connectors of a glyph assembly in MathML Core

**Clause**: MathML Core, Candidate Recommendation of June 24, 2025, [5.3.1 “The `GlyphAssembly` table”](https://www.w3.org/TR/2025/CR-mathml-core-20250624/#the-glyphassembly-table): the conditions for a valid assembly, and the definition of `o_max`.

**What the text says.** An assembly is valid only if the start and the end connector of every part are at least as long as the least overlap, `o_min`. The overlap `o_max` is no more than the start connector of any part but the last one, and no more than the end connector of any part but the first one, where these two are not extenders.

**The problem.** Parts are drawn from the left to the right, or from the bottom to the top, and each overlaps the one before it. So where two parts meet, the end connector of the earlier one meets the start connector of the later one: the start connector of the first part and the end connector of the last one meet nothing, unless such a part is an extender, which stands beside itself when it is repeated. OpenType says that the length of a connector is 0 where a part has none (`GlyphAssembly`, the connectors of a `GlyphPart`), and that is what fonts have at the two outer ends.

- The condition refuses every such font when `o_min` is above 0.
- The definition of `o_max` leaves out the start of the last part and the end of the first one, which meet others, and keeps the two that are 0. Then `o_max` is 0, and every connection is open.

**An example.** The left parenthesis of STIX Two Math, in the file that HarfBuzz has for its tests, has three parts: the lower hook with connectors of 0 and 250, an extender with 1,000 and 1,000, and the upper hook with 250 and 0; `minConnectorOverlap` is 100. By the condition the assembly is not valid, for 0 is less than 100. By the definition `o_max` is at most the least of the starts 0 and 1,000 and of the ends 1,000 and 0, which is 0. With the two outer ends left out it is at most 250, which is what the two hooks have for the extender.

**What the transcription does.** `Fonts.MathTable.connectors` has the connectors at which parts meet, and both the condition (`Fonts.MathTable.isValid`) and the overlap (`Fonts.MathTable.overlapFor`) go by these.

**Proposed change.** In the condition, except the start connector of the first part and the end connector of the last one, if these are not extenders; and in the definition of `o_max` exclude the first part from the start connectors, and the last one from the end connectors.
