# Slips in UAX #14

**Clause**: UAX #14, version 18.0.0, §5.1; the places are in the table, by the class and the number of the sentence under its heading. The words of the text are not here (spec 003 FR14).

§5.1 describes each class with other properties or with examples, and calls the data file normative (§5/prose-2, §5.1/requirement-1). In six places it says something else than `LineBreak.txt` or the rules of §6 in the same version. The first three are left from older versions, in which the classes were so.

| Place | What it has | What the file or the rules have |
|---|---|---|
| AL, heading-18/table-2 | U+0600 to U+0604, U+06DD and U+110BD among the format characters with AL | They have NU, as all signs in front of numbers have: U+0605, U+0890, U+0891, U+08E2 and U+110CD, too, and U+19DA, which no row of NU names (heading-67/prose-6) |
| HL, heading-57/prose-3 | Between a Hebrew letter and what is none, a character with HY or BA is a hyphen | LB21a has HY and HH. HH was a part of BA up to version 16.0.0. What has BA today, as U+2013, can have a break behind it there |
| VF, heading-77/prose-2 and prose-3 | The viramas with VF, and those that stay with CM, have the Indic_Syllabic_Category Pure_Killer | The two with VF, U+1BF2 and U+1BF3, have Reordering_Killer, and nothing else has that value. Of Pure_Killer all have CM or SA, but for U+16D6B and U+16D6C of Kirat Rai, which are letters |
| SA, heading-73/prose-3 | All characters with one of five categories in the blocks of its table, unless they are of another class | So it is, and SA has 25 signs, digits and marks of punctuation with other categories there, and the seven letters U+11740 to U+11746 of Ahom, behind the end of the row, which has the block as it was before version 14.0.0 |
| CM, heading-41/prose-4 | All marks, unless they are listed elsewhere | U+1A7F, a mark of Tai Tham, has CM where all others of its block have SA |
| ID, heading-54/table-1 | Most of what is assigned in some blocks | Not so U+3099 to U+309E, which are marks and signs for the repetition of a Kana, with CM and NS |

**What the transcription does.** The values are those of the file. `Unicode.Segmentation.LinesTest` has every table and every sentence of §5.1 as a theorem about all code points, with these places as they are in the file: `format_characters`, `hebrew_letters`, `viramas_at_the_end`, `complex_scripts` and `blocks_of_ideographs`.

**What engines do.** ICU, by which Chromium and WebKit find the ends of lines, makes its classes of the same file, in version 17.0.0 in the version set. What a browser gives for a Hebrew letter in front of U+2013 is in `spec-data/uax14/18.0.0/examples.txt` by the text, and hasn't been asked of each browser.

**Known elsewhere.** Not searched yet.
