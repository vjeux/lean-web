# Three streams of the ITU's suite lack a zero byte that the text wants before some units

**Clause**: ITU-T H.264, edition of June 2026: §B.1.2, units 6 to 8. A unit is a sentence, a formula or a table, counted in its section from 1.

**What the text says.** A NAL unit in a byte stream begins behind the three bytes `00 00 01`. One more zero stands before these when the unit is a sequence parameter set, a picture parameter set, or the first one of an access unit.

**The problem.** The streams `cama1_vtc_c`, `cama2_vtc_b` and `cama3_vtc_b` of ITU's conformance suite begin with a sequence parameter set behind three bytes, and the picture parameter set behind it has no fourth byte either. The other 241 streams have it everywhere that a type of a unit asks for it.

**What decoders do.** FFmpeg 9.1 and the JM reference software 19.1, run on Jan 1 2027, show the pictures of all three. To find a unit nobody needs the fourth byte: the steps of §B.2 go by the three.

**What the transcription does.** It reads a unit behind three bytes wherever they stand, and does not ask for the fourth. So these three units are marked as what asks something of whoever makes a stream.

**Known elsewhere.** Not searched yet. We did not report it.
