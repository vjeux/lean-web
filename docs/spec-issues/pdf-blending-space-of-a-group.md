# In which space a group mixes its colors

**Clause**: ISO 32000-2:2020 with its corrections, 11.6.6 with table 145, 11.7.2 and 11.4.7.

**What the text says.** `CS` of a group or of a page says in which space its colors are mixed. Every color becomes one of that space first. In `DeviceCMYK`, for one, `Screen` makes white of red on black, for the red has no black ink in it. `K`
makes a page a knockout group like any other one.

**The problem.** The text is clear, and both viewers do otherwise. They mix all colors in red, green and blue, for groups, for pages and for soft masks, and they don't ask a page for its `K`. Only a space with one component makes a difference
in Firefox's viewer, where the group becomes gray as a whole when it is done.

**What the transcription does.** By the rule at the head of [DIFFERENCES.md](../../DIFFERENCES.md) colors are mixed in the space of the device on every screen (`Pdf.Target.spaceOf`, `Pdf.Target.spaceOfPage`), and a page is no knockout group
there (`Pdf.Render.pageAt`). Where the space of a group has one component the viewers differ: `standard` does as the text says, `firefox` makes such a group gray with the numbers of BT.709 for red, green and blue, as its viewer does, and in
`chromium` it has all of its colors. A group whose space no color can be mixed in (11.3.4), such as `Lab`, is refused by `standard` and shown by both viewers.

**What viewers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 show the page of `tests/profiles/iso32000-2/blending-space-of-a-group.case` in red (Jan 1 2027), and differ in `group-with-a-gray-space.case`. PDFium reads `CS` of a group only for
the color behind a soft mask. In pdf.js it is `groupOptions.isGray` in `buildFormXObject` and `#convertGroupToGray`.

**A report would say.** Nothing is wrong in the text.

**Known elsewhere.** It is not among the corrections of the PDF Association's Errata Collection 3, and its public list was not searched.
