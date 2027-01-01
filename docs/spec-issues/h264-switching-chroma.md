# The chroma of SP and SI slices: an index, a sign and a scale

**Clause**: ITU-T H.264, edition of June 2026: §8.6.1.2, units 24, 37, 39 and 44 (Equations 8-425, 8-428, 8-429 and 8-431), and §8.6.2.2, units 10, 30, 32 and 35 (Equations 8-435, 8-439, 8-440 and 8-441). A unit is a sentence, a formula or a table, counted in its section from 1.

**What the text says.** In an SP or SI slice the prediction of a macroblock goes through the forward transform, is quantized, and comes back through the ordinary inverse transform. For chroma, three things in these formulas differ from what the rest of the text needs.

| What | Where | What is there | What is read |
|---|---|---|---|
| the index | units 37 and 44, and 32 and 35 | the four DC coefficients of a component are put into a 2×2 matrix line by line (Equation 8-427), but the levels are taken from it, and the results put back, column by column | line by line in all of them |
| the sign | units 24 and 39, and 10 and 30 | the sign of a coefficient is multiplied in before the shift to the right, which rounds a negative number down | behind the shift, as for luma (Equations 8-420 and 8-432), so that a number and its negative are rounded alike |
| the scale | unit 35 | for pictures that switch, the DC coefficients after the 2×2 transform are copied as they are | scaled with the quantization parameter, as in unit 44 (Equation 8-431), for the inverse transform takes them as they come (§8.5.12.1, unit 12) |

Taken as it stands, the index exchanges the second and the third block of each chroma plane, even in a macroblock without any level.

**What shows it.** ITU's conformance suite has two streams with SP slices, `sp1_bt_a` and `sp2_bt_b`, each with 39 such slices in 400 pictures of 176×144, and the decoded pictures beside them. With these formulas read as said above, all 800 pictures here have the samples of the suite: MD5 `ca0b3580f448cc1e07f81a4756273b59` and `77fef826070d3d17174529b16765bb24`. With the formula of any of the units 24, 37, 39 and 44 taken back to what the text has, and the others as they are, the first SP picture of `sp1_bt_a` has other chroma samples than the suite's. Its luma is the same in every case.

The suite has no picture that switches. Two things show §8.6.2.2:

- **The JM reference software 19.1** gives our samples for five of six small streams with switching SP slices. In the sixth the second and the third DC level of a component differ, and there it reads Equations 8-428 and 8-440 as they are written. That is why its pictures differ from the suite's in `sp1_bt_a` too: with Equation 8-428 as it stands, our first 20 pictures of that stream are JM's, byte for byte.
- **What such pictures are for.** By §8.6, units 6 and 8, a picture that switches can give the samples of an ordinary SP picture out of another prediction. So we took 1,000 random SP pictures as JM decodes them, without levels that its index exchanges, and worked out from the samples alone, without our decoder, which levels a switching SP slice and an SI slice need for them. In 1,618 of 2,000 cases such levels exist, and each of these streams gives exactly the samples of the SP picture. In the others, rounding or clipping has made samples that no levels lead to.

The JM software reports errors for every SI macroblock that we made, so it says nothing about them. FFmpeg 9.1 decodes SP and SI slices like P and I slices, without these transforms, and gives other pictures for the suite's two streams.

**What the transcription does.** `corrections.txt` in `subprojects/codecs/crates/codecs-notation/src/h264/` has each sign with its place. The small streams are examples of §8.6 in `examples.txt`.

**Where it comes from.** The draft JVT-G050r1 of June 2003 has the index and the sign already, and there luma's formulas have the sign in the same place as chroma's. The edition of 2026 has the sign behind the shift for luma only. In which edition that changed is not known.

**Known elsewhere.** Not searched yet. We did not report it.
