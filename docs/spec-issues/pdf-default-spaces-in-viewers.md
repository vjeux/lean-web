# Where the default color spaces count

**Clause**: ISO 32000-2:2020 with its corrections, 8.6.5.6.

**What the text says.** With `DefaultRGB` among the resources every color of `DeviceRGB` is one of that space, however the space was chosen: by `rg`, by `cs`, for an image or a shading, and below an `Indexed`, a `Separation`, a `DeviceN` or a
`Pattern` space. The same holds for `DefaultGray` and `DefaultCMYK`.

**The problem.** The text is clear. Firefox's viewer never asks for these three. Chromium's does where `cs`, `CS` or an image has the name of the space itself, and not for `g`, `rg` and `k`, for a shading, and below another space.

**What the transcription does.** By the rule at the head of [DIFFERENCES.md](../../DIFFERENCES.md) they count on every screen only where they do in Chromium, and not at all in `firefox` (`Pdf.Context.spacesFor`). On a device that prints they
count wherever the text says.

**What viewers do.** Chromium 159.0.8154.112 and Firefox 162.0.2, shown a page with ten ways to paint red, and the pages of `tests/profiles/iso32000-2/default-spaces.case` and `default-spaces-for-a-name.case`, on Jan 1 2027. In PDFium it is
`CPDF_DocPageData::GetColorSpaceInternal`, which looks for them when it is given resources, and `Handle_SetRGBColor_Fill`, which takes the space of the device. pdf.js has none of the three names.

**A report would say.** Nothing is wrong in the text.

**Known elsewhere.** It is not among the corrections of the PDF Association's Errata Collection 3, and its public list was not searched.
