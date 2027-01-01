# What a subpath of a single place paints

**Clause**: ISO 32000-2:2020 with its corrections, 8.5.3.3.1 (sentences 3 and 4) and 8.5.4 (sentence 5).

**What the text says.** A subpath whose points are all at one place encloses the pixel that lies under it, unless it is a single `m` at the end of the path. What comes out depends on the device and is of little use. A clip has the same area as `f`.

**The problem.** Both viewers leave nothing of a page with such a clip, and show nothing for a place that is only closed (`m h f`). For a segment that ends where it began (`m l f`) Chromium's viewer shows a pale spot over four pixels, and
Firefox's nothing.

**What the transcription does.** By the rule at the head of [DIFFERENCES.md](../../DIFFERENCES.md) no screen has anything for a clip of one place or for one that is only closed. A segment without a length has its pixel in `standard` and in
`chromium` (`Pdf.Region.ofFillOn`). On a device that prints each of them has its pixel.

**What viewers do.** Chromium 159.0.8154.112 and Firefox 162.0.2, shown the page of `tests/profiles/iso32000-2/place-that-clips.case` and one with a segment without a length, on Jan 1 2027.

**A report would say.** Nothing is wrong in the text, which says itself that the result depends on the device.

**Known elsewhere.** It is not among the corrections of the PDF Association's Errata Collection 3, and its public list was not searched.
