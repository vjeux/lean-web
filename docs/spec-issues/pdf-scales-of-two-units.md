# Which scale holds where a user's unit has none of its own

**Clause**: ISO 32000-2:2020 with its corrections, 13.6.7.2 and table 325, `USm` and `USn`.

**What the text says.** A model can have a unit from when it was made (`TU` with `TSm` and `TSn`), and one that a user has put in its place (`UU` with `USm` and `USn`). By the table `USm` and `USn` are 1.0 where they are left out. The algorithm of
13.6.7.2 goes through both in turn with the same two variables, and sets `m` for a user's unit only if `USm` is defined.

**The problem.** With `TU`, `TSm` 2, `UU` and `USn` 3, and no `USm`, the table gives m = 1 and the algorithm leaves the 2 of the unit that the user has replaced.

**What the transcription does.** `Pdf.Model.unitsOf` follows the algorithm, which says with *shall* how the lengths are mapped, so `m` stays 2 there. Whoever gives both scales with a unit, as most files do, gets the same by both.

**What viewers do.** Neither PDFium nor pdf.js shows measurements of a model. Others were not asked.

**A report would say.** The algorithm could set both variables to 1.0 before it reads a user's unit, or the table could say that the scale of the older unit holds.

**Known elsewhere.** It is not among the corrections of the PDF Association's Errata Collection 3, and its public list was not searched.
