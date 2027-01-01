# Frames that fill a gap can have the order counts of other frames

**Clause**: ITU-T H.264, edition of June 2026: §8.2.1, units 14 to 28, with §8.2.1.2 and §8.2.5.2. A unit is a sentence, a formula or a table, counted in its section from 1.

**What the text says.** Each frame has an order count for its top field and one for its bottom field. Among the pictures since the last one that began anew, no two may have the same count for the same field, and no count of another picture may lie between the two of a frame (units 25 to 27). When numbers of frames are left out on purpose, frames stand in for them. With counts of the types 1 and 2 these are among the pictures that are compared (unit 22), and with counts of type 0 they are not (unit 20). Their own counts come from the formulas that real pictures have, with both differences taken as 0 (§8.2.5.2, unit 22).

**The problem.** The stream `MR5_TANDBERG_C` of the conformance suite that ITU has on its server can't keep to that. Its counts are of type 1, with a cycle of seven references and the steps 1, 4, −3, 4, −2, −1, 4, which are 7 together, and the bottom field is 5 below the top field. Each of its pictures adds 5 to its bottom field itself, so both of its fields have one count; a frame that stands in adds nothing. Its 24th picture has the number 14 and follows the number 8. The eight frames before, since the last picture that began anew, have the counts 1, 5, 18, 12, 23, 7, 11 and 10, and picture 14 gets 14 − 1 = 13.

| Number | Steps up to it | Top | Bottom | What §8.2.1 does not allow there |
|---|---|---|---|---|
| 9 | 7 + 5 | 12 | 7 | frame 4 has 12, and frame 6 has 7 |
| 10 | 7 + 2 | 9 | 4 | the counts of frames 2 and 6, which are 5 and 7, lie between them |
| 11 | 7 + 6 | 13 | 8 | picture 14 has 13 |
| 12 | 7 + 4 | 11 | 6 | frame 7 has 11 |
| 13 | 7 + 3 | 10 | 5 | frame 8 has 10, and frame 2 has 5 |

The text does not contradict itself: a stream with gaps can keep to all of it, as the examples of §8.2.1, unit 22, show. It is this stream that the text does not allow.

**What decoders do.** The JM reference software 19.1 and FFmpeg 9.1, run on Jan 1 2027, decode all of its 300 pictures, and their samples are those that the suite has beside the stream: MD5 `5f5f14beca549172487bb74c4d3ba8f9`. By its source, FFmpeg gives a frame that stands in the count of the last reference and 2 more, for both of its fields; which counts the JM software gives is not known.

**What the transcription does.** The condition is asked of the pictures that a stream has, and not of the frames that only stand in for others (`checks.txt` in `subprojects/codecs/crates/codecs-notation/src/h264/`). So unit 22 is not kept to for them, and the stream decodes with the samples of the suite. Nothing else looks at these counts in a stream without B slices.

**Where it comes from.** The stream's own description names the document JVT-G050 as what it keeps to. We read both versions of that draft, of March and June 2003. The condition on the counts is there already, for all pictures alike. But nothing there gives the frames that stand in any counts: that came later, and with it the sentence that has them compared. So the stream can keep to the draft that it names. In which edition the later sentences came is not known.

**Known elsewhere.** Not searched yet. We did not report it.
