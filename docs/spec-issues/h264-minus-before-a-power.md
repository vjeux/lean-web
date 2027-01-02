# A minus sign that is done before a power

**Clause**: ITU-T H.264, edition of June 2026: §5.8, units 2 to 6 with Table 5-1, and the ranges of §7.4.2.1.1, units 90, 92 and 96, §7.4.3, units 83, 86 and 89, §8.2.1, units 29 and 34, §8.5.10, units 12 and 18, and others like these in §8.5.11.2, §8.5.12.1, §8.5.12.2, §8.5.13.1, §8.5.13.2, §D.2 and §E.2.1. A unit is a sentence, a formula or a table, counted in its section from 1.

**What the text says.** A table has the operations in rows, and where no parentheses stand, what is in a higher row is done first. A minus sign in front of one operand is in the second row, and the power in the third one. Many ranges begin with a minus sign in front of a power of two, without parentheses.

**The problem.** By the table the sign belongs to the 2, and the power is that of a number below zero: positive for an even exponent. The ranges of a transform have the exponent 7 and the bits of a sample, 15 for 8 bits, and there it makes no difference. For 9 bits it is 16: by the table the range of a level (§8.5.12.1, unit 5) goes from 65,536 to 65,535, and no number is in it, not even 0. So no stream with 9 bits could keep to the text. The note below the table says that its order is that of C, and C has no sign for a power.

**What decoders do.** A picture with samples of 9 bits whose two blocks have the levels 65,535 and -65,536: the stream `h264/8.5.12.1/5/4` of our examples. FFmpeg 9.1 and the JM reference software 19.1, run on Jan 2 2027, take both, and show 511, the brightest sample, for the first one and 0 for the second one (MD5 of the planes from both: 1fc447c6c6b33561cd2712def1d4807d).

**What the transcription does.** The sign stands in front of the whole power, as in mathematics, so that the range goes from -65,536 to 65,535: a power of two is a shift in parentheses there (`laid.rs` in `codecs-notation`). `Codecs.Notation.Expr.isOrdered` has all other rows of the table as they are, and the suite `codecs/notation` asks it of each tree.

**Known elsewhere.** Not searched yet. We did not report it.
