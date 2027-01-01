# What the flags `ReadOnly`, `Locked` and `LockedContents` keep a user from

**Clause**: ISO 32000-2:2020 with its corrections, table 167.

**What the text says.** An annotation with `ReadOnly` doesn't answer a user, and not their clicks, if it is no widget. One with `Locked` can't be deleted or moved, and of one with `LockedContents` a user can't change what it says,
such as the value of a field.

**The problem.** The text is clear, and both viewers do otherwise.

**What the transcription does.** By the rule at the head of [DIFFERENCES.md](../../DIFFERENCES.md) every profile does what both viewers do, and where only one of them departs its profile does so alone:

| | `standard` | `chromium` | `firefox` |
|---|---|---|---|
| A link with `ReadOnly` is clicked | it leads on | the same | the same |
| A check box or a radio button with `LockedContents` is clicked | it changes | the same | the same |
| Somebody fills in a text or a choice with `Locked` or `LockedContents` | it has the value | the same | the same |
| The same with both flags | it has the value | the same | the field isn't there |
| Somebody deletes, moves or changes an annotation that is no field | as the flags say | no viewer does this | only both flags together keep them from it |

It is `Pdf.Session.hit?`, `Pdf.Session.filled?` and `Pdf.Annotation.canChange`.

**What viewers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 were given the files of `link-that-is-read-only.case`, `fields-with-locked-contents.case` and `text-that-is-locked.case` in `tests/profiles/iso32000-2/` on Jan 1 2027, with clicks and keys, and
Firefox three highlights that somebody deletes in its editor: one without flags, one with `Locked` and one with both, of which only the last one stayed. pdf.js reads both flags at one place, for `noHTML`. PDFium has names for
all three and asks for none of them.

**A report would say.** Nothing is wrong in the text.

**Known elsewhere.** It is not among the corrections of the PDF Association's Errata Collection 3, and its public list was not searched.
