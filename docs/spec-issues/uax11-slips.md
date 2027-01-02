# Slips in UAX #11

**Clause**: UAX #11, version 18.0.0; the places are in the table, by the heading and the number of the sentence under it.

Two of the definitions of the six widths say of the counterparts of a character what the data has otherwise for a few of them. The words of the text are not here (spec 003 FR14).

| Place | What it has | What the data gives |
|---|---|---|
| §4/prose-3, ED2 | The characters to which the fullwidth ones are decomposed are narrow without being marked so | U+FFE6 is decomposed to U+20A9, which has Halfwidth, as ED3 itself says of it. All other 102 lead to a character with Narrow |
| §4/prose-5, ED3 | The characters to which the halfwidth ones are decomposed are wide without being marked so | Seven signs, U+FFE8 to U+FFEE, are decomposed to U+2502, U+2190 to U+2193, U+25A0 and U+25CB, which have Ambiguous. They are wide in an East Asian text only |

**What the transcription does.** The values are those of `EastAsianWidth.txt`, which the annex calls the list of all of them (§6.3). The rest of both definitions holds of every code point: what has Fullwidth is what has a decomposition of type `<wide>`, and what has Halfwidth is what has one of type `<narrow>`, and U+20A9. `Unicode.WidthsTest.fullwidth_characters`, `halfwidth_characters` and `counterparts_of_explicit_widths` say so.

**What engines do.** No program of JavaScript reads the property, so nothing there shows it.

**Known elsewhere.** Not searched yet.
