# Slips in the extensions of JPEG 2000: lengths, equations and boxes that say something else than they mean

**Clause**: ITU-T T.801 (06/2021), the sections below. ISO/IEC 15444-2:2021 is the same text under another name.

**What the text says.** Its words are not here, since they are the ITU's. In each of these places it says something that another place of it contradicts.

| Where | What stands there | What is meant, and by what |
|---|---|---|
| A.2.3 | The field for blocks that overlap by one sample has 8 bits | 16, as tables A.7 and A.11 have it |
| A.3.6, equation A-5 | The length of a CBD segment is called `Lmct`, and both of its cases have the same value of `Ncbd` | `Lcbd`, and the second case is the one in which the highest bit of `Ncbd` is 0: there is one byte for each component then, as table A.30 has it |
| A.3.10, table A.41 | An NLT segment is at least 12 bytes long | 6, which equation A-7 gives for no curve and for the change of signs. Nothing stands behind `Tnlt` there |
| A.3.10, equation A-7 | The values of a table take `Npoints` times their size, and by table A.46 `Npoints` is the number of points less one | The number of points itself, which K.2.2 calls `Npoints` |
| K.2.1.2, equation K-3 | The largest value of a component with a sign is that of one without, `2^b - 1` in both cases | `2^(b-1) - 1`: by K.2.1 and K.2.1.1 values are normalized so that the largest one is +1, and below 0 the curve is the same turned round |
| K.2.2 | A value stands between `D_k` and `D_(k+1)`, and is less than the second one | For the largest one, to which greater ones are clipped, there is no such `k`. It stands at the end of the last line |
| K.2.3 | The input of the change of signs is called `Z` and its output `Y` | The other way round than in K.1.1 and in K.2.1, where `Y` goes into a curve and `Z` comes out. The equation itself is clear |
| M.5.1.1, M.5.1.2 | A component registration box | The codestream registration box of M.11.7.7. There is no other |
| M.11.7.2, M.11.7.4.1 | Table M.26 has the largest values of the samples, and table M.33 the offsets of CIELAB | M.24bis and M.29bis. M.26 is the format of a field, and M.33 the values of `Otyp` |
| M.11.7.6, tables M.33 and M.34 | `Otyp` 1 has no more fields if `Otyp` is 0. The fields for a color that stands for nothing are there where `Otyp` isn't 2, and not where it is | If it is 1, and the other way round, by the text above them. It also names a field `PR` that nothing describes |
| M.11.26, M.11.27, table M.13 | The types `dxml` and `hxml` are `0x786D 6C64` and `0x786D 6C68` | `0x6478 6D6C` and `0x6878 6D6C`, if the letters are right: these numbers spell `xmld` and `xmlh` |

**What the transcription does.** `Pdf.Jpeg2000` does what is meant: a CBD has one byte or as many as components, an NLT without a curve is 6 bytes long and nothing is said of it, and a curve takes values with a sign as parts of `2^(b-1) - 1`. Both readings of K-3 give the same for values without a sign. The two boxes say nothing of an image, and `itu-tables` knows their numbers.

**What decoders do.** OpenJPEG 2.5.4, which both browsers' viewers have, takes a CBD with one byte for each component and refuses one with a depth for all. It has no curves. Nothing else was looked at.

**A report would say.** Each row above.

**Known elsewhere.** Not looked for. We report nothing ourselves (spec 002 FR8).
