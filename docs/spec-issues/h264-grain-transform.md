# The transform of film grain goes the wrong way

**Clause**: ITU-T H.264, edition of June 2026: §D.2.21, units 100 to 103, Equations D-24 and D-25. A unit is a sentence, a formula or a table, counted in its section from 1. H.265 has the same formulas in its edition of January 2026 (D-13 and D-14).

**What the text says.** To make grain with certain frequencies alone, a block of 16×16 random numbers loses those that are not wanted, and an inverse cosine transform makes samples of what is left. The text calls it the unitary inverse one and writes it as the matrix times the block times the transposed matrix. The element of the matrix in line `i` and column `j` is the cosine of `i * ( 2 * j + 1 ) * π ÷ 32`, times a factor that depends on `i` alone.

**The problem.** With that matrix `i` is a frequency and `j` a place. The product as it is written takes samples to frequencies, which is the forward transform. The inverse one of it is the transposed matrix times the block times the matrix. With the formula as it stands a block of which only the lowest frequency is left has its numbers in one corner, and not one value everywhere. The text's own word, inverse, and what it says about the cuts as frequencies hold for the other order alone.

**What FFmpeg does.** FFmpeg 9.1, run on Jan 2 2027 on a gray picture of 64×64 samples with a message of this kind: with both upper cuts at 2 the grain is smooth, the mean square of the difference between two neighbors being 0.13 of the variance, and with both at 14 it is rough, 1.73 of it. That is so when a number of the block is a frequency. The JM reference software 19.1 puts no grain in.

**What the transcription does.** `Codecs.H264.FilmGrain.transform` has the matrices in the order of the inverse transform.

**Known elsewhere.** Not searched yet. We did not report it.
