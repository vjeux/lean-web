# Where a glyph finds what it names

**Clause**: ISO 32000-2:2020 with its corrections, 7.8.3.

**What the text says.** A glyph of a Type 3 font is a content stream, and can name fonts, images and the like. Their dictionary is the first one of these: that of the stream itself, that of its font, that of the page, and
what the page inherits.

**The problem.** The text is clear, and no viewer does so for the third one. Where a string stands in a form with resources of its own, both take the form's and not the page's. In this page `G` is red, and in the form green:

```
page:   /Resources <</XObject <</F 7 0 R /G 8 0 R>>>>      content: /F Do
form F: /Resources <</Font <</T 6 0 R>> /XObject <</G 9 0 R>>>>   content: BT /T 3 Tf 1 1 Td (a) Tj ET
glyph:  1 0 d0 /G Do
```

**What the transcription does.** `Pdf.Context.glyphResources` takes those of the stream that shows the string, in every profile, by the rule at the head of [DIFFERENCES.md](../../DIFFERENCES.md). Where the string stands in the
page's own content, these are the page's.

**What viewers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 show the glyph in green (Jan 1 2027, `tests/profiles/iso32000-2/glyph-without-resources.case`). In PDFium it is `CPDF_StreamContentParser::FindFont`, which
gives the font the resources of the stream that it stands in, and in pdf.js `loadType3Data`.

**A report would say.** The third place could be the resources of the stream that shows the glyph, as viewers do.

**Known elsewhere.** It is not among the corrections of the PDF Association's Errata Collection 3, and its public list was not searched.
