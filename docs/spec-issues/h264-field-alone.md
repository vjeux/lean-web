# A field without the other one of its frame has no size of its own to be shown in

**Clause**: ITU-T H.264, edition of June 2026: §C.4.5.3, units 18 to 27, with §7.4.2.1.1, units 125 and 137. A unit is a sentence, a formula or a table, counted in its section from 1.

**What the text says.** A picture can be coded as two fields, each with every other line. When the other field of a frame never comes, the buffer of pictures has a field that is not paired. It is a picture like any other: it is the first one by its order count at some time, it is cut by the rectangle of the sequence, and it is given out (units 19, 24 and 27). The rectangle has the coordinates of a frame, and of a field it takes those samples that lie in it (§7.4.2.1.1, unit 137). So what comes out there is one field: half the lines.

**The problem.** All other pictures of the stream that are given out are frames, or two fields of one frame, and have twice as many lines. The text does not say how a display shows a field between them, and what has to show a video needs one size for all of its pictures.

**What decoders do.** The JM reference software 19.1 and FFmpeg 9.1, run on Jan 1 2027 on small streams of 16×32 samples:

| Stream | JM reference software | FFmpeg |
|---|---|---|
| a frame, a top field alone, a frame | 3 pictures; in the second, the lines of the field and gray ones, 128, by turns | 2 pictures, without the field |
| five top fields, one behind the other | 5 pictures with gray lines | 3 pictures, those of the last three, with each line twice |
| a frame, three bottom fields, a frame | 5 pictures, three with gray lines | 3 pictures; in the second, the lines of the third field twice |

By its source, FFmpeg counts the fields in a row that have no other one, and gives one out when there were more than one before it.

**What the transcription does.** Each such field is given out when the text says so, with each of its lines twice, so that all pictures have one size (`Decoded.given` in `subprojects/codecs/lean/Codecs/H264/Decode.lean`). These are the samples that FFmpeg gives where it shows a field. For prediction nothing changes: there the field alone is used, as §8.4.2.1 says.

**Where it comes from.** Not searched yet.

**Known elsewhere.** Not searched yet. We did not report it.
