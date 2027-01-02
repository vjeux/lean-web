# Streams of the ITU's suite lack a zero byte that the text wants before some units

**Clause**: ITU-T H.264, edition of June 2026: §B.1.2, units 6 to 8. A unit is a sentence, a formula or a table, counted in its section from 1.

**What the text says.** A NAL unit in a byte stream begins behind the three bytes `00 00 01`. One more zero stands before these when the unit is a sequence parameter set, a picture parameter set, or the first one of an access unit.

**The problem.** 17 of the 244 streams of ITU's conformance suite lack it.

| Where | Streams |
|---|---|
| before two of six parameter sets (unit 7) | `cama1_vtc_c`, `cama2_vtc_b`, `cama3_vtc_b` |
| before the first slice of every picture but the first one (unit 8) | `CAMP_MOT_MBAFF_L30`, `CAMP_MOT_MBAFF_L31`, `CAPCM1_Sand_E`, `CAPCMNL1_Sand_E`, `CVMP_MOT_FLD_L30_B`, `CVMP_MOT_FRM_L31_B`, `cabac_mot_fld0_full`, `cabac_mot_frm0_full`, `cabac_mot_mbaff0_full`, `cabac_mot_picaff0_full`, `cavlc_mot_fld0_full_B`, `cavlc_mot_frm0_full_B`, `cavlc_mot_mbaff0_full_B`, `cavlc_mot_picaff0_full_B` |

**What decoders do.** FFmpeg 9.1 and the JM reference software 19.1, run on Jan 1 2027, show the pictures of all 17. To find a unit nobody needs the fourth byte: the steps of §B.2 go by the three.

**What the transcription does.** A decoder reads a unit behind three bytes wherever they stand, and doesn't ask for the fourth. Who holds a stream to its text is told of it (`wrongAround` in `Codecs/H264/Units.lean`), and says so of these 17.

**Known elsewhere.** Not searched yet. We did not report it.
