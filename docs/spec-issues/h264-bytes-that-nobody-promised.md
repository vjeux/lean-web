# A picture may not have more than half of its plain size when nobody says anything about it

**Clause**: ITU-T H.264, edition of June 2026: §E.2.1, units 262 to 269. A unit is a sentence, a formula or a table, counted in its section from 1.

**What the text says.** A sequence can promise how large its pictures are at most, as a part of what their macroblocks have without any compression. The number 0 stands for no promise. Where the number isn't there, it is taken as 2, and that the pictures keep to it is a requirement of bitstream conformance (units 267 and 269). So a stream without these parameters may have no picture with more bytes than half of its samples have.

**The problem.** Macroblocks can have their samples as they are (`I_PCM`), and a picture of such alone has more than twice of that. Two streams of the ITU's conformance suite for H.264 are made of them, and neither has the parameters. In `CVPCMNL1_SVA_C` each of the 30 pictures has more than the 76,032 bytes that are allowed, the largest 106,773; in `CVPCMNL2_SVA_C` both have more than 691,200, the larger one 891,029. A third stream has no such macroblocks and is beyond it in 9 of its 300 pictures: `CAPM3_Sony_D`, with up to 25,180 bytes where 19,008 are allowed. Counted are the slices' units, as unit 263 has it.

**What decoders do.** FFmpeg 9.1 and the JM reference software 19.1, run on Jan 1 2027, show all pictures of the three, and their samples are those that the ITU has beside them. No sample depends on the promise.

**What the transcription does.** It asks for it where a picture ends (`checks.txt` beside the reader of the text), of a stream that somebody wants to hold to its text, and says for these three that they don't keep to it. A decoder asks nothing that the parameters of §E.1 promise (`isOutOfDecoder` in `Codecs/H264/Check.lean`).

**Known elsewhere.** Not searched yet. We did not report it.
