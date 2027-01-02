# Tables of real fonts that are not whole

`fonts/tables` reads every table of the font corpus and of HarfBuzz's test fonts: 14,040 tables in 1,055 fonts. In 13,722 of them each byte is read as exactly one number, or is one of up to three zeros that fill something up. 226 are tables that OpenType 1.9.1 has no structure for, such as Apple's and Graphite's, and the suite skips them. 92 fail, all in the test fonts of HarfBuzz 15.2.0 (`test/`, in the folders below), and this page says what each of them has. In none is it something that the readers do wrong: the bytes were looked at one font at a time, on Dec 29 2026.

## What the next edition has (38)

These are described in the fifth edition of ISO/IEC 14496-22 and in the proposals of HarfBuzz's authors, and not in OpenType 1.9.1. The expectations say so with `after 1.9.1`.

| Tables | What they have |
|---|---|
| 12 of `GSUB` and `GPOS` in `feature-variation-conditions.ttf` and in `feature-variation-precision-*-legacy*.ttf` | conditions of the formats 2 to 5; OpenType has format 1 |
| 16 of `GSUB` and `GPOS` in `feature-variation-precision-*-lookup*.ttf`, `feature-variation-universal*.ttf` and `4e9f0bc6….ttf` | `FeatureVariations` of version 1.1, which goes on after its records with an array of lookup variations. A reader of version 1.0 takes the table for what it knows, as the standard asks for minor versions, and does not see the rest |
| 10 of `avar` in fonts with `avar2` or `RobotoDelta` in their names, and in `TestAvar2Instance.ttf` | version 2 |

## An older version (6)

`CBDT` and `CBLC` of `chromacheck-cbdt.ttf`, `3cf6f8ac….ttf` and `ee39587d….ttf` say version 2.0. OpenType has 3.0 only, and of a major version that is not known it says that a table must not be read (`otff#table-version-numbers/28`). FreeType and HarfBuzz read both.

## Bytes that nothing leads to (24)

| Tables | What they have |
|---|---|
| `CFF ` of six `MathTestFont*.otf`, of `55c88ebb….ttf`, `663aef6b….ttf`, `a014549f….ttf`, `341421e6….ttf`, `757ebd57….ttf`, `7e14e788….ttf`, `TestCMAP14.otf`, `TestGPOSTwo.otf`, `TestGSUBOne.otf` and `TestKERNOne.otf` | after an INDEX without objects, `0000`, the two bytes `01 01`: the size of its offsets and its first offset. By #5176, §5, an INDEX without objects ends after its count, which is 0, so it has 2 bytes. Offsets lead to everything after them, so nothing goes wrong |
| `CFF ` of `cff1_encoding_many_codes.otf` | 121 bytes after an encoding of the format 1 with two ranges |
| `GSUB` of `AdobeVFPrototype.WA.gpos.otf` | 4 zeros after the header of version 1.0: room for the offset that version 1.1 has |
| `GDEF` of `Cantarell.A.otf`, `Cantarell-VF-ABC.otf`, `RocherColorGX.abc.ttf` and `a232bb73….ttf` | 4 or 6 zeros after the header, for the same reason: a header of version 1.0 or 1.2 with the size of 1.3 |
| `MATH` of `MathTestFontPretendToBeCambria.ttf` | 25,498 zeros at the end, so that the table has 25,722 bytes: HarfBuzz knows an old version of Cambria Math by that size (`is_bad_cambria`) |
| `MVAR` of `NotoSans-VF.abc.mvar_record_size_12.ttf` | records of 12 bytes, of which OpenType has 8, one after the other as `valueRecordSize` says (`mvar#table-formats/4`) |

## Broken on purpose, or by chance (24)

| Tables | What they have |
|---|---|
| `GSUB`, `GPOS` and `glyf` of `36f8e7f3….ttf` and `ecc344a5….ttf` | bytes that a fuzzer changed |
| `GDEF`, `GSUB`, `GPOS` and `OS/2` of `clusterfuzz-testcase-minimized-hb-shape-fuzzer-5753845452636160` | the same, and offsets beyond the end of the file |
| `CBDT` and `CBLC` of `7b6ce3c3….ttf` and `f1c90411….ttf`, `CBDT` of `738df86a….ttf` | bitmaps for more glyphs than their offsets reach, for the bounds of HarfBuzz's reader |
| `COLR` of `colr-short-colorline.ttf` | a color line that says it has 4 stops, where the table has room for 3 |
| `COLR` of `NotoColrEmojiGlyf-Regular.subset.ttf` | version 1 with a header that ends before the last two offsets |
| `STAT` of `stat-current-unknown.ttf` | an axis value of the format 42 |
| `GSUB` of `context-format6.ttf` | a context of the format 6 |
| `CFF2` of `varc-short-cff2.otf` | a FontDICTSelect whose sentinel is not the number of glyphs |
| `GSUB` of `HarfBust.ttf` | ligatures that share their bytes, and offsets beyond the end: a game that HarfBuzz's authors play with shaping |
| `GSUB` of `bad-gsub.otf` | subtables that lie on top of each other |
| `loca` of `932ad513….ttf` | nothing: the table has 0 bytes |
| `kern` of `OpenSans-Regular.ttf` | 18,694 pairs in one subtable. They need 112,178 bytes, and the field `length` has 16 bits, so it says 46,642. HarfBuzz ignores the length of the last subtable, and FreeType reads as many pairs as fit into it |
