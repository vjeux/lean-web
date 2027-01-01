# A linear animation whose line doesn't begin at 0

**Clause**: ISO 32000-2:2020 with its corrections, table 313, `Linear`.

**What the text says.** A keyframe animation has a line of time from `r0` to `r1`. With the style `Linear` it is driven from its beginning to its end, again and again, and the place on the line at the time `ta` is
`t = (m(ta − t0) + r0) % (r1 − r0)`.

**The problem.** For `r0 = 0` that is right. With a line from 10 to 20 the formula gives 0 at the beginning, and from there on the places from 0 to 10, none of which is on the line. The formula for `Oscillating` beside it adds `r0` outside, and
gives places from `r0` to `r1`.

**What the transcription does.** `Pdf.Model.Motion.at?` adds `r0` behind the remainder: `t = (m(ta − t0)) % (r1 − r0) + r0`. So the animation goes from beginning to end, as the sentence says, and for `r0 = 0` it is the formula.

| | `r0 = 0`, `r1 = 10`, at 3 | `r0 = 10`, `r1 = 20`, at 0 | `r0 = 10`, `r1 = 20`, at 3 |
|---|---|---|---|
| the formula | 3 | 0 | 3 |
| here | 3 | 10 | 13 |

**What viewers do.** Neither PDFium nor pdf.js plays 3D artwork. Others were not asked.

**A report would say.** `r0` belongs outside of the remainder.

**Known elsewhere.** It is not among the corrections of the PDF Association's Errata Collection 3, and its public list was not searched.
