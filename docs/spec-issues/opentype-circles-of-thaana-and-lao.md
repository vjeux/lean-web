# Marks of Thaana and Lao on a dotted circle

**Clause**: “Developing OpenType Fonts for Thaana Script” and “… for Lao Script”, as Microsoft's pages about OpenType 1.9.1 have them: “Shaping Engine”, “Analyze Characters” and “Invalid Combining Marks”.

**What the text says.** The engine “verifies valid diacritic combinations” before it asks the font for anything.

> Combining marks and signs that appear in text not in conjunction with a valid consonant base are considered invalid. Uniscribe displays these marks using the fallback rendering mechanism defined in the Unicode Standard […], i.e. positioned on a dotted circle.

Without U+25CC in the font they are “displayed on the missing glyph shape (white box)”. A letter of Thaana has one fili, and a letter of Lao one mark of each class of a table; a second one “is placed on a dotted circle”, too. The circle is among the glyphs alone, and the text stays as it is.

**The problem.** No browser does it.

**Fonts.** Letters have 500 units, the dotted circle 700, the glyph for missing characters 1000, and marks none. The names are those of `subprojects/fonts/tests/sentences/`.

| Text | By the pages | In all three browsers |
|---|---|---|
| A mark alone (`a-mark-alone`) | 700 | 0 |
| A space with 200 units, and a mark (`a-mark-behind-a-space`) | 900 | 200 |
| A letter of Thaana with three filis (`three-filis`) | 1900, with two circles | 500 |
| A letter of Lao with two marks of one class (`two-marks-of-below1`) | 1200 | 500 |
| A mark alone, in a font without a circle (`a-mark-alone-without-a-circle-in-the-font`) | 1000 | 0 |

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 leave every mark where it is and check nothing. All three shape with HarfBuzz, and the WebKit is the build for Linux; CoreText was not asked. HarfBuzz has circles for the scripts of India, Khmer, Myanmar and those of the Universal engine; the browsers were not asked about these pages yet.

**What the transcription does.** The same as the browsers: `Fonts.Script.thaana` and `Fonts.Script.lao` look at no combination of marks.

**Known elsewhere.** Not searched yet.
