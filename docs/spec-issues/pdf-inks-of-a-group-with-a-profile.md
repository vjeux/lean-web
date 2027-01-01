# Whether a group with a profile for four inks has the ink `Cyan`

**Clause**: ISO 32000-2:2020 with its corrections, 11.7.2 (sentences 3 and 19) and 8.6.5.7 (sentences 3 to 6), beside 11.7.3 (sentences 28 to 31).

**What the text says.** In a group whose space is an ICC profile for CMYK, `DeviceCMYK` is that space, and `Cyan`, `Magenta`, `Yellow` and `Black` are its components, also where the device itself has other ones. That was added to 11.7.2 by a
correction. 11.7.3 has it the other way: a group whose space is `ICCBased` has no component `Cyan` that could be painted, so a `Separation` of `Cyan` has to become a color of its other space there.

**The problem.** Both can't hold, for a profile with four components is an `ICCBased` space.

**What the transcription does.** `Pdf.InkContext.has` takes 11.7.2. Three other statements hold then: 8.6.5.7 says that such a space has all that `DeviceCMYK` means, and names the inks of a `Separation` space for it; 11.7.3 itself leaves out groups
that are converted to `DeviceCMYK` by 8.6.5.7 (sentence 28); and its example about a group without `Cyan` holds for every profile with one or three components. With 11.7.3 taken to the letter the sentence of 11.7.2 says nothing. On a screen
nobody can tell: both viewers mix colors in red, green and blue (`pdf-blending-space-of-a-group.md`), and a `Separation` is always a color of its other space there.

**What viewers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 paint `Cyan` in a group with `DeviceCMYK` by its tint transformation (Jan 1 2027).

**A report would say.** 11.7.3 could name the profiles with one and three components, or leave out those for CMYK.

**Known elsewhere.** It is not among the corrections of the PDF Association's Errata Collection 3, and its public list was not searched.
