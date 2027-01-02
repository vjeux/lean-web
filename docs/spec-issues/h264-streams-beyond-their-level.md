# Streams of the ITU's suite that are beyond what their own headers promise

**Clause**: ITU-T H.264, edition of June 2026: §A.2.3, unit 2, §A.3.1, unit 31, §A.3.2, units 19 and 24, §A.3.3, units 7, 8 and 28, and §E.2.1, units 263, 267, 270 and 275. A unit is a sentence, a formula or a table, counted in its section from 1.

**What the text says.** A sequence says which profiles it keeps to and what its level is, and each has limits for what its macroblocks may need. Whoever makes a stream keeps to them, so that a decoder for that level always has enough time and room.

**The problem.** 57 of the 244 streams of the ITU's conformance suite do not. In brackets is the most that a stream has, and what is allowed.

| What | Streams |
|---|---|
| §A.2.3, unit 2: a sequence of the extended profile has `direct_8x8_inference_flag` | 4: `FM2_SVA_C`, `NL3_SVA_E`, `SVA_NL1_B`, `cavlc_mot_frm0_full_B` |
| §A.3.1, unit 31: vectors in two macroblocks that stand behind one another | 2: `alphaconformanceG/alphaconformanceG` (27 of 16), `alphaconformanceG/test8b43` (27 of 16) |
| §A.3.2, unit 19: the same in the high profiles | 30: `FREH10-2` (28 of 16), `FRExt_MMCO4_Sony_B` (18 of 16), `HPCADQ_BRCM_B` (22 of 16), `HPCAFLNL_BRCM_C` (26 of 16), `HPCAFL_BRCM_C` (24 of 16), `HPCALQ_BRCM_B` (22 of 16), `HPCAMAPALQ_BRCM_B` (25 of 16), `HPCAMOLQ_BRCM_B` (32 of 16), `HPCANL_BRCM_C` (23 of 16), `HPCAQ2LQ_BRCM_B` (32 of 16), `HPCA_BRCM_C` (23 of 16), `HPCVFLNL_BRCM_A` (26 of 16), `HPCVFL_BRCM_A` (24 of 16), `HPCVMOLQ_BRCM_B` (30 of 16), `HPCVNL_BRCM_A` (23 of 16), `HPCV_BRCM_A` (23 of 16), `Hi422FR11_SONY_A` (25 of 16), `Hi422FR12_SONY_A` (26 of 16), `Hi422FR2_SONY_A` (28 of 16), `Hi422FR3_SONY_A` (30 of 16), `Hi422FR4_SONY_A` (27 of 16), `Hi422FREXT16_SONY_A` (18 of 16), `Hi422FREXT19_SONY_A` (21 of 16), `PPH444P10_SejongUniv_A` (24 of 16), `PPH444P1_2008` (26 of 16), `PPH444P2_2008` (27 of 16), `PPH444P3_2008` (28 of 16), `PPH444P4_2008` (26 of 16), `PPH444P5_2008` (28 of 16), `alphaconformanceG/test7a43` (26 of 16) |
| §A.3.2, unit 24: bits of a macroblock | 3: `HPCAMOLQ_BRCM_B` (2726 of 2176), `HPCAQ2LQ_BRCM_B` (4564 of 3200), `HPCVMOLQ_BRCM_B` (2230 of 2176) |
| §A.3.3, unit 7: no pair of vectors for less than 8×8 samples | 7: `FREH10-2`, `Hi422FR12_SONY_A`, `Hi422FREXT18_SONY_A`, `Hi422FREXT19_SONY_A`, `PPH444P3_2008`, `PPH444P4_2008`, `PPH444P5_2008` |
| §A.3.3, unit 8: samples that the vectors of an 8×8 block reach over, 576 at most | 13: `CVBS3_Sony_C` (1377), `CVFI2_SVA_C` (1040), `CVMA1_TOSHIBA_B` (588), `CVMANL1_TOSHIBA_B` (588), `CVMANL2_TOSHIBA_B` (588), `CVMAQP3_Sony_D` (1786), `CVMP_MOT_FLD_L30_B` (3240), `CVSE3_Sony_H` (1073), `CVSEFDFT3_Sony_E` (918), `cavlc_mot_fld0_full_B` (918), `cavlc_mot_frm0_full_B` (928), `cavlc_mot_mbaff0_full_B` (1260), `cavlc_mot_picaff0_full_B` (1200) |
| §A.3.3, unit 28: macroblocks of a slice, a quarter of the largest picture | 4: `FREH10-1` (8160 of 2048), `FREH10-2` (8160 of 2048), `Hi422FREXT16_SONY_A` (4080 of 2048), `Hi422FREXT17_SONY_A` (8160 of 2048) |
| §E.2.1, unit 263: bytes of a picture, where nobody spoke of them | 7: `CAPM3_Sony_D` (25180 of 19008), `CVPCMNL1_SVA_C` (106773 of 76032), `CVPCMNL2_SVA_C` (891029 of 691200), `PPCV444I7_SejongUniv_A` (126363 of 22176), `PPH444I7_SejongUniv_A` (118035 of 22176), `PPH444P10_SejongUniv_A` (117933 of 22176), `PPH444P9_Mitsubishi_A` (998368 of 806400) |
| §E.2.1, unit 270: bits of a macroblock, where nobody spoke of them | 3: `HPCAMOLQ_BRCM_B` (2726 of 2176), `HPCAQ2LQ_BRCM_B` (4564 of 3200), `HPCVMOLQ_BRCM_B` (2230 of 2176) |

The four last ones have their three planes coded apart. Those are one picture, whose bytes count together, and its macroblocks are those of one plane and have no chroma (§6.2, unit 58; §6.3, unit 11; §7.4.3, unit 64), so that such a picture may have a third of the bytes of one whose planes are coded together.

**How we know.** We counted it with the JM reference software 19.1, run on Jan 2 2027 with one line of output for each macroblock (its type, its vectors, its bits) and one for each picture (its bytes, its decisions), and held these numbers to the tables of the text. `h264-counted.txt` and `h264-held.txt` of `codecs-tests` have them, and the suite `codecs/held` holds `Codecs.H264.brokenBy` to both: first the counts as they are, then the places.

**What decoders do.** FFmpeg 9.1 and the JM reference software 19.1, run on Jan 1 2027, show the pictures of all of them. No sample depends on a limit.

**What the transcription does.** A decoder asks for none of it (`isOutOfDecoder` in `Codecs/H264/Check.lean`). Who holds a stream to its text is told of it.

**Known elsewhere.** Not searched yet. We did not report it.
