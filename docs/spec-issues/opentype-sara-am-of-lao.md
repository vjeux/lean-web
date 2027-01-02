# Which Sara Am of Lao is two glyphs

**Clause**: “Developing OpenType Fonts for Lao Script”, as Microsoft's pages about OpenType 1.9.1 have it: “Analyze Characters”, and the table under “Invalid Combining Marks”.

**What the text says.** U+0EB3, the vowel sign AM, looks like a ring above the letter (NIGGAHITA, U+0ECD) and a letter behind it (AA, U+0EB2). Two sentences say who takes it apart:

> In the case where an above mark does not exist on the preceding base consonant, the 'ccmp' feature will be used to decompose the AM into the NIGGAHITA and AA glyphs. […] If there is a tone mark on the base consonant already, the analysis engine will decompose the AM and reorder the NIGGAHITA to between the base consonant and the tone mark.

And the table of classes says of AM without any condition that it “is decomposed into two glyphs (NIGGAHITA and AA). The NIGGAHITA is of class ABOVE1”, of which a letter can have one.

**The problem.** The page doesn't agree with itself: read by the first sentence, the character stays whole in a font whose `ccmp` has no rule for it, and by the table it doesn't. It says nothing of a letter that has another mark above than a tone mark, but that the ring is the second one of its class then and gets a dotted circle.

**Fonts.** Letters have 500 units, AM 350 or 400, AA 300, NIGGAHITA none, and the glyph for missing characters 1000. The names are those of `subprojects/fonts/tests/sentences/`.

| Font and text | By the page | In all three browsers |
|---|---|---|
| `ccmp` AM → 100. A letter and AM (`am-is-left-to-ccmp`) | 600 | 800 |
| A letter and AM, without a rule (`am-without-a-rule`) | 850 by the sentence, 800 by the table | 800 |
| A letter and AM in a font without AA and NIGGAHITA (`sara-am-on-a-letter-without-glyphs-for-its-parts`) | 900 | 1500 |
| A letter, a vowel above it, and AM (`am-behind-a-vowel`) | 1500, with a circle | 800 |
| A letter, a tone mark and AM: NIGGAHITA goes below the tone mark (`sara-am-behind-each-mark-of-the-second-level`, `am-puts-niggahita-behind-the-letter`) | 2535 and 400 | the same |
| A letter, a vowel above it, and AM: where NIGGAHITA goes (`sara-am-behind-each-mark-of-the-first-level`) | on a circle of its own, behind the vowel | below each of the seven vowels |

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 take every AM apart before they ask the font for anything, also where the font has no glyph for the parts, and NIGGAHITA goes below all marks above that stand right in front of AM, but not below a mark under the letter. All three shape with HarfBuzz, and the WebKit is the build for Linux; CoreText was not asked.

**What the transcription does.** The same: `Fonts.Script.amsOfLao`. A part without a glyph has the one for missing characters.

**Known elsewhere.** Not searched yet. The page about Thai has a rule of its own for Sara Am, and was not held to the browsers yet.
