# Slips in what RFC 6716 says of its program

**Clause**: RFC 6716, September 2012, §4.1.3.3, §4.2.7.5.2, §4.2.7.5.3, §4.2.7.5.4, §4.2.7.5.6, §4.2.7.5.8, §4.2.7.9.2, §4.2.8, §4.3, §4.3.2.2, §4.3.3, §4.3.4.3, §4.3.5, §4.3.7, §4.3.7.1, §4.4, §5.1.2.3, §5.1.5.

**What the text says.** Its Appendix A is a program in C, and that is the codec: “should the description contradict the source code of the reference implementation, the latter shall take precedence” (§6). §4 and §5 describe the same in sentences, formulas and tables.

**The problem.** In these places they describe something else. A decoder that does what they say gives other samples, and by the first five rows it loses its place in the bytes. The last row is about the encoder:

| Section | What it says | What the program does |
|---|---|---|
| §4.3.3, 57 | a boost of a band is `min(8*N, max(48, N))`, where N has been the bins of one channel | `N` has those of both channels (`celt_decode_with_ec`) |
| §4.3.3, 60 | a boost can be coded while what is read and its cost are below `total_bits` plus `total_boost` | below `total_bits`, from which each boost has been taken already, as 62 says |
| §4.3.3, 90 and 95 | 8 eighths of a bit are kept for the end of skipping, and for dual stereo, when more than 8 are left | when 8 or more are left (`compute_allocation`) |
| §4.3.3, 105 | what the trim changes is divided by 64 | it is shifted to the right by 6 bits, so that a negative number goes down |
| §4.3, table 56; §4.3.5, 2 | the flag against a collapse has the PDF {1, 1}/2, like the ones above it | it is a raw bit, from the end of the frame |
| §4.3.4.3, 10 and 13 | a rotation adds `sin(theta)*x_j` to one number and takes `sin(theta)*x_i` from the other one | the other way round: these are the rotations of the encoder (`exp_rotation1`) |
| §4.3.4.3, 1 | each vector is rotated | only where twice the pulses are fewer than the samples (`exp_rotation`) |
| §4.3.7, 5 | the whole of the window is squared | the sine inside is, as in Vorbis, whose window 4 says it is. Only so do the squares of both halves give 1, as 6 wants it |
| §4.3.7.1, 4 | the octave is a number from 0 to 6 | from 0 to 5, as in table 56 and for the 1,022 of 6 |
| §4.3.7.1, 12 and 13 | the filter takes `y(n-T+1)` twice, and `y(n-T+2)` twice | the samples on both sides: `y(n-T+1)` and `y(n-T-1)`, `y(n-T+2)` and `y(n-T-2)` (`comb_filter`) |
| §4.2.8, 14 and 15 | the first sample has the weights of the frame before | it is one step further: `min(i - j + 1, n1)` (`silk_stereo_MS_to_LR`) |
| §5.1.5, 6 | a last byte is not written when it is 0 | it is, which shows where the buffer is full: then the encoder says that there was no room (`ec_enc_done`) |

And these have a wrong name or a wrong number, without which nothing is decoded otherwise:

| Section | As it is printed | Read as |
|---|---|---|
| §4.1.3.3, 3 and 4 | `idcf[k]` | `icdf[k]` |
| §4.2.7.5.2, tables 17 and 21 | the row `g` between 5 and 7 | the row 6 |
| §4.2.7.5.3, 12 | weights from 1819 on | from 1838 on |
| §4.2.7.5.4, 13 | no comma before `max_center_Q15[i]` | with one |
| §4.2.7.5.6, 39 and 41 | `p_Q16[d2-1][k]))` | with one `)` |
| §4.2.7.5.8, 3 and 8 | `silk_LPC_inverse_pred_gain_QA()` | `LPC_inverse_pred_gain_QA()` |
| §4.2.7.5.8, 14 | `d_PLC-1` | `d_LPC-1` |
| §4.2.7.5.8, 15 | a filter is unstable when `DC_resp > 4096` | `>= 4096`. The sum was 4096 for 290,808,060 filters out of 1,065,212,928 random frames, and the recursion behind that line finds each of them unstable as well |
| §4.2.7.5.8, 38 | `t_Q24[k-1][n]` | `num_Q24[k-1][n]` |
| §4.2.7.9.2, 6 | `gain_Q16[i]` | `gain_Q16[s]` |
| §4.3.2.2, 4 | `quant_fine_energy()` | that is the encoder's; the decoder has `unquant_fine_energy()` |
| §4.3.3, 60 and 62 | `dynalloc_loop_log` | `dynalloc_loop_logp` |
| §4.3.3, 82 | `ilog2(end-start)` bits | the table `LOG2_FRAC_TABLE`, as 93 says: eighths of a bit, for one value more than there are bands |
| §4.3.3, 100 | “48 128th bits per MDCT bin” | 24, which is what 98 works out |
| §4.3.7, 7 | `mdct_backward` | `clt_mdct_backward` |
| §4.4, 6 | `celt_decode_lost()` in `mdct.c` | in `celt.c` |
| §5.1.2.3, 1 | “a single binary symbol” | a symbol of as many as the table has |

**How they were found.** By reading each sentence beside the lines of the program that do it. Then the formulas of §4.1, §4.2.7.1, §4.2.7.4, §4.2.7.5, §4.3.4.2 and §5.1, as they are printed, ran against the functions of the program with random numbers, two million each, and gave the same; every row of the tables was looked for in the program's; and for the first table the program was compiled with what the text says in each of its places, which changed what it decodes: these packets are examples of the sentences (`spec-data/rfc6716/2012-09/examples.txt`).

**What the transcription does.** It is the program, with the changes of RFC 8251 (`Codecs.C.Opus`). No line of it is corrected. The marks of the sentences above name the function that does it, and this page.

**What others do.** FFmpeg 9.1 has a decoder and an encoder of its own (`libavcodec/opus/`), which by their source do as the program in all places of the first table but one: in §4.2.8 the decoder begins with the weights of the frame before, as the text says. §4.2.7.9 allows small differences there.

**Known elsewhere.** The RFC Editor has three errata for this text. 4853 is verified and belongs to it: the sign of §5.1.1. 4392, held for an update, is about delays in §2, and 4829 about a letter in the table of contents. None is about the places above. They are kept for the batch that goes out when the port is complete (spec 002 DEC-5).
