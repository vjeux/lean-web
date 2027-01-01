# A digit is missing in the base point of W-448

**Clause**: SP 800-186, February 2023, 3.2.1.7, G_x.

**What the text says.** G_x in decimal, and behind it the same number in base 16:

> 4845591495304045936995492052586696895690942404582120401876601327870\ 7488544448718179093092246578436395339258964122909157403566534562907

> (=0xaaaaaaaa aaaaaaaa aaaaaaaa aaaaaaaa aaaaaaaa aaaaaaaa aaaaaaaa 00000000 00000000 00000000 00000000 00000000 00000000 0000cb91)

**The problem.** They are two numbers. The second one in decimal is 484559149530404593699549205258669689569094240458212040187660132787074885444487181790930922465784363953392589641229091574035665345629073, with a 3 at its end that the first one doesn't have. With the second one the point is on the curve.

**What the library does.** W-448 isn't here: no browser and no Node has it (spec 063 DEC-3). The generator of the other curves, `crates/curve-gen`, refuses a number whose two forms differ.

**Known elsewhere.** NIST's table of corrections has two lines for this text, of which none is about it (the table of Dec 28 2026). It is kept for the batch that goes out when the port is complete (spec 002 DEC-5).
