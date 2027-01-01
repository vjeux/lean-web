# What the inks `All` and `None` paint on a screen

**Clause**: ISO 32000-2:2020 with its corrections, 8.6.6.4 (sentences 16 to 22) and 8.6.6.5 (sentences 42 to 49).

**What the text says.** The ink `All` of a `Separation` space stands for all that a device has: on a screen its tint is taken from the whole light, so that all of it is black. `None` leaves nothing on the page, in a `Separation` space and in a
`DeviceN` space that has no other ink. For both names of a `Separation` space a reader doesn't look at the other space and at the tint transformation. Of a `DeviceN` space with the subtype `NChannel` each ink that a device doesn't have is
taken by itself, with the space that the document has for it.

**The problem.** The text is clear, and both viewers ask for the tint transformation in most of these cases:

| | the text | Chromium | Firefox |
|---|---|---|---|
| `All` | each light is `1 - tint` | the tint transformation | the same |
| `None`, for a path, a text or a stroke | nothing | nothing | the tint transformation |
| `None`, for an image or a shading | nothing | black | the tint transformation |
| `DeviceN` with `None` alone | nothing | the tint transformation | the same |
| `DeviceN` of the subtype `NChannel` | each ink by its own space | the tint transformation | the same |
| `All` with a tint transformation that is none | each light is `1 - tint` | each component of the other space is the tint | the same |

**What the transcription does.** By the rule at the head of [DIFFERENCES.md](../../DIFFERENCES.md) every screen does what both viewers do, and where they differ each of them does so in its own profile and `standard` as the text says. It is
`Pdf.InkContext.colorOf`, `Pdf.Context.discards`, `Pdf.Context.spaceFor` and `Pdf.ColorSpace.readFrom`. A device that prints has all of it by the text.

**What viewers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 were shown pages with each of these rows on Jan 1 2027, and `tests/profiles/iso32000-2/inks-of-a-screen.case` and `ink-none-on-a-screen.case` have most of them. In PDFium it is
`CPDF_SeparationCS::GetRGB` and `CPDF_DeviceNCS::GetRGB`: the first one has no color for `None`, and where an image or a shading asks for one all the same, it is black (`CPDF_ColorSpace::GetRGBOrZerosOnError`). pdf.js makes an
`AlternateCS` of every space of both families and doesn't look at the names.

**A report would say.** Nothing is wrong in the text.

**Known elsewhere.** It is not among the corrections of the PDF Association's Errata Collection 3, and its public list was not searched.
