# Slips in JBIG2: steps, names and tables that others are meant by

**Clause**: ITU-T T.88 (08/2018), the sections below. ISO/IEC 14492 is the same text under another name.

**What the text says.** Its words are not here, since they are the ITU's. In each of these places it names something else than it means, and what it means follows from another place of the same text.

| Where | What stands there | What is meant, and by what |
|---|---|---|
| 4.2, beside table 22 | `m_g` is the horizontal index of the grid, and `n_g` the vertical one | The other way round: 6.6.5.1 and 6.6.5.2 multiply `n_g` by `HRX`, and the grid of H.1 is right only so |
| 6.4.5, step 4 a | Behind the last strip it goes on with step 4 | Step 5, which has the result. By step 4 it would never end |
| 6.4.5, step 4 c ii | A value that is none leads to step 3 d | Step 4 d |
| 6.4.5, step 4 c viii | What is outside of the region is left out in step 3 c ix | Step 4 c x, which draws |
| 6.4.2, table 9 | A table with the name `SBHUFFFDS` | `SBHUFFDS`, as everywhere else |
| 6.5.5, step 4 b | `HCEIGHT` in the sum of a new height | `HCHEIGHT`, which stands on the left of it |
| 6.5.8.2.2, step 4 | The table for `SBHUFFRDX`, where the offset on Y is decoded | `SBHUFFRDY`. Both are table B.15 there |
| 6.6.5.1, figure 26 | The lower arrow goes to `HGY – HRX` | `HGY + HRX`, as the formula of the same section has it |
| 6.7.5, step 4 a | A pattern has `HPH` rows | `HDPH`, the name in tables 24 and 27 |
| 7.2.8, second example | `02 FD`, for a segment that others name, and which is the last one to name the first and the eighth of nine | `FD 02`: by 7.2.4 the lowest bit is that of the segment itself, and a bit that is 0 says that it was the last time |
| 7.2.8, second example | Numbers of two bytes belong to segments from 256 to 65535 | From 257 to 65536, by 7.2.5 |
| 7.4.3.1.7 | Table 29 has the runs of lengths, in two places | Table 32 |
| 7.4.6.3 | The places of twelve adaptive pixels have 32 bytes | 24, as many as it lists |
| 7.4.7.5, table 38 | The template and the prediction are those of 7.4.6.2 | 7.4.7.2, for this is a refinement |
| 7.4.8.6 | The size of the first stripe is how far its last row is from 0, so that one of five rows fits a largest size of four | From the row above the page: by 8.2, step 2, a page has as many rows at first as the largest stripe |
| B.5, table B.7 | The row from −64 on goes to −32, where the next one begins | To −33: it has five bits |
| E.2.5 | The decimals of table E.1 are the numbers divided by 4/3 of 0x8000 | They are divided by 43690, not 43690 2/3, so that the last digits differ: 0x5601 is 0.503937 there and would be 0.503929 |
| E.2.6, figure E.8 | The loop goes back behind the box that shifts A and C, so that it never ends where one shift isn't enough | In front of that box: “one bit at a time” is what E.2.6 says beside it, and figure C.8 of ITU-T T.800, for the same procedure, goes there |
| E.2.7, figure E.9 | Behind a byte of eight 1s the code keeps the bits of `0x7FFFFF`, three of which have just been written | `0xFFFFF`, as figure C.9 of T.800 has it, and as the example of H.2 needs it: with the other mask its 23rd byte becomes 0x38, and the text has 0x37 |
| H.1, step 9 j xvii | The fourth instance has its corner at (8, 5) | (23, 5), as the list behind it has |
| H.1, steps 37 f xi and 39 d ix | The second instance is called the first one | The second |
| H.1, step 39 d xviii | The fourth instance is called the third one | The fourth |

In colors, which PDF doesn't have, table 30 lists one color with two numbers.

**What the transcription does.** `Pdf.Jbig2` does what is meant. The tables are read from the text by `itu-tables`, which knows the two rows of table B.7 that meet (`OVERLAPS` in `jbig2.rs`), and refuses any other such pair. `Pdf.Jbig2Test` runs all examples; the second header of 7.2.8 comes out as the text describes it only with its two bytes exchanged, and the test has both.

**What decoders do.** Table B.7 in the program that the ITU gives out with the text (annex K) has -64 and -32 as the beginnings of two rows. The other places were not compared.

**A report would say.** Each row above.

**Known elsewhere.** Not looked for. We report nothing ourselves (spec 002 FR8).
