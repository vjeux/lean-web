# Who asks for the rendering intent of a page

**Clause**: ISO 32000-2:2020 with its corrections, 8.6.5.8 with table 69, and 8.6.5.5 (sentence 24).

**What the text says.** `ri`, the entry `RI` and the entry `Intent` of an image say how a color of CIE is to become one of the device. By `AbsoluteColorimetric` the white of a page keeps its tint on a screen with another white. An intent that
stands in an ICC profile says nothing.

**The problem.** The text is clear, and both viewers do otherwise. They take the way of a profile that is for the perceptual intent, whatever the page says and whatever the profile says, and white is white for all four intents.

**What the transcription does.** By the rule at the head of [DIFFERENCES.md](../../DIFFERENCES.md) every screen does so, too: `Pdf.Screen.device` asks a profile for that way and brings each white to that of the screen. A device that prints goes by
the intent (`Pdf.Screen.byText`).

**What viewers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 show green for all four intents by a profile whose ways lead to green, red and blue (Jan 1 2027, `tests/profiles/iso32000-2/rendering-intents.case`), and white for a `CalGray` and a
`Lab` space with the white D50, by the relative and by the absolute intent. In PDFium `Handle_SetRenderIntent` is empty, and `IccTransform::CreateTransformSRGB` always asks Little CMS for the perceptual intent. In pdf.js `setRenderingIntent` is
empty, and `IccColorSpace` always asks for `Intent.Perceptual`.

**A report would say.** Nothing is wrong in the text.

**Known elsewhere.** It is not among the corrections of the PDF Association's Errata Collection 3, and its public list was not searched.
