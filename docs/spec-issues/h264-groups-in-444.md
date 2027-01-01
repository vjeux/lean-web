# Three streams of the ITU's suite have groups of slices in profiles that allow none

**Clause**: ITU-T H.264, edition of June 2026: §7.4.3, units 3 to 5, with §A.2.7, units 4 and 5, §A.2.10, unit 2, and §A.2.11, unit 2. A unit is a sentence, a formula or a table, counted in its section from 1.

**What the text says.** The macroblocks of a picture can be in several groups, each with slices of its own (§8.2.2). Only the baseline and the extended profile allow that, and in these two the slices can come in any order. In all other profiles a slice begins at no smaller address than any slice before it in the picture, or in its plane, when the planes are coded apart (§7.4.3, units 4 and 5). The profiles for 4:4:4 allow neither groups nor slices in any order.

**The problem.** The streams `PPCV444I7_SejongUniv_A`, `PPH444I7_SejongUniv_A` and `PPH444P10_SejongUniv_A` of the conformance suite that ITU has on its server are in the profiles 44, 244 and 244. Their planes are coded apart, and each plane has three groups of slices, which go by turns in runs of 25, 21 and 11 macroblocks. The five slices of a plane begin at the addresses 0, 65, 25, 94 and 46: first those of the first group, then those of the second, then the one of the third. The third slice begins before the second one, so the text refuses all three streams in their first picture.

**What decoders do.** The JM reference software 19.1, run on Jan 1 2027, decodes the 100 pictures of each, and gives the same samples for all three. FFmpeg 9.1 decodes no stream whose planes are coded apart. The suite has no samples beside these streams.

**What the transcription does.** In the profiles 44 and 244, a picture with groups of slices may have slices that begin before others (`has_groups_all_the_same` in `checks.txt` in `subprojects/codecs/crates/codecs-notation/src/h264/`). Everything else that the text asks where slices have an order is asked of these streams too: the slices of a group stand in the order of their addresses, and no other group stands between them (§7.4.1.2.5, units 7 and 19).

**Where it comes from.** The description beside each stream names a document, w9442, as what the stream keeps to. We have not seen that document.

**Known elsewhere.** Not searched yet. We did not report it.
