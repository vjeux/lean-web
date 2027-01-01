# One or two zeros behind the last NAL unit belong to it by one clause and not by another

**Clause**: ITU-T H.264, edition of June 2026: §B.1.1, unit 1, §B.1.2, unit 11, and §B.2, units 11 to 14, with §7.4.1, unit 75. A unit is a sentence, a formula or a table, counted in its section from 1.

**What the text says.** A byte stream can have bytes of zeros behind each NAL unit, as many as it likes (§B.1.1). A unit ends before the next three bytes `00 00 00` or `00 00 01`, or at the end of the stream (§B.2). Its last byte is not zero (§7.4.1, unit 75).

**The problem.** Between two units both clauses say the same: with the beginning of the next one there are always three such bytes. Behind the last unit there can be one zero or two, and no three bytes that end it. Then §B.2 gives the zeros to the unit, and the unit ends with a zero, which it may not.

**Who has such streams.** Three of the 244 of ITU's conformance suite end with two zeros: `cama1_vtc_c`, `cama2_vtc_b` and `cama3_vtc_b`.

**What decoders do.** FFmpeg 9.1 and the JM reference software 19.1, run on Jan 1 2027, show the pictures of a stream with one or two zeros at its end as they show those of the stream without them.

**What the transcription does.** Zeros at the end of a stream are those that stand behind a unit, and the unit ends before them (`withoutZeros` in `subprojects/codecs/lean/Codecs/H264/Units.lean`). A unit whose length is said by something else, as in an MP4 file, is refused when its last byte is zero.

**Known elsewhere.** Not searched yet. We did not report it.
