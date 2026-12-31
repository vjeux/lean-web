# Marks and names that do not match in the classes of boxes

**Clause**: ISO/IEC 14496-12:2026, §8.7.7.2, §8.8.8.2, §8.9.5.2, §8.11.4.2, §8.12.6.2, §9.2.4.1, §9.2.4.4, §9.4.1.2, §10.11.2, §12.2.4.2, §12.2.5.2; ISO/IEC 23008-12:2026, §8.4.2, §11.2.1.2, and page 13 of its second amendment; ISO 21496-1:2025, C.2.2.

**What the text says.** The texts define their boxes by classes of a syntax description language (ISO/IEC 14496-34). A program reads every one of them, 288 of the first, 81 of the second and 3 of the third. Sixteen lines cannot be read as they are printed:

| Section | What is there | What is read |
|---|---|---|
| 14496-12 §8.7.7.2 | the brace that ends a block is missing before its `else` | with it |
| 14496-12 §8.8.8.2 | no semicolon behind the field `sample_flags` | with it |
| 14496-12 §8.9.5.2, §9.2.4.4 | one closing brace at the end where two are open | with both |
| 14496-12 §8.11.4.2 | the block behind `else`, with the `item_ID` of 32 bits, is not closed | closed behind the field |
| 14496-12 §8.12.6.2 | the width of `group_ID` opens a parenthesis and does not close it | with it |
| 14496-12 §9.2.4.1, §9.4.1.2 | no semicolon behind the last field, an array in one and `SSRC` in the other | with it |
| 14496-12 §10.11.2 | two closing braces are missing behind the last field | with them |
| 14496-12 §12.2.4.2, twice | no semicolon behind a call with `layout_channel_count` | with it |
| 14496-12 §12.2.5.2 | a width says how many bytes a number of bits needs in words of mathematics, a number beside `ceil` without a sign between them | as `8 * ((size + 7) / 8)` |
| 23008-12 §8.4.2 | a loop's header ends with a brace where its parenthesis should end | with the parenthesis |
| 23008-12 §11.2.1.2 | a name has a space where all other places have an underscore, `field_size` | with the underscore |
| 23008-12, amendment 2, page 13 | one closing brace at the end where three are open | with all three |
| 21496-1 C.2.2 | a condition asks for `minimum_version`, which is no field of that class but of the one that its first field has | as `version.minimum_version` |

**Names with other capitals.** Four classes are named in another way than they are defined: `Fullbox` for `FullBox` (twice, in the boxes `txtC` and `mime`), `URIbox` for `URIBox`, `FDPacketBox` for `FDpacketBox`, and `LCTheaderExtension` for `LCTheaderextension`. Nothing here reads the boxes that they are in, so these stay as they are.

**What can be meant.** Nothing else, for the indentation shows where a block ends, and a field ends where the next one begins. In §12.2.5.2 the comment behind the line says what the width is for: the bits up to a whole byte.

**What shows it.** One of these classes is needed for every image: the `PrimaryItemBox` of §8.11.4.2. With the brace behind the wider field, both versions of it name the item that Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 show, in files that a program wrote for this project (`tests/profiles/heif/`). The other classes are for films and for boxes that no browser asks for.

**What the transcription does.** `corrections.txt` of `subprojects/codecs/crates/boxes` and of `subprojects/images/crates/heif-texts` have what stands there and what is read, by the section and the line. A correction whose line is not there any more is an error, so that another edition is noticed.

**Known elsewhere.** Not looked for: these texts have no public list of their mistakes.
