# Three rows of the tables of UAX #29

**Clause**: UAX #29, version 18.0.0, §3.1, table 2, the row Control, and §5.1, table 4, the rows Format and Numeric. The words of the text are not here (spec 003 FR14).

The tables say which characters have each value of Grapheme_Cluster_Break, Word_Break and Sentence_Break. The annex calls the files normative and the lists of the tables illustrative (§3.1/prose-1, §3.1/prose-2, §5.1/prose-1, §5.1/prose-2), and where a character is in two rows the upper one counts (§1.1/prose-12). Three rows give other characters than the files of the same version.

| Row | What it has | What the file has |
|---|---|---|
| Control, table 2 | the format characters but for some that it names, in a row above Extend | without the 96 tags U+E0020 to U+E007F, which are Extend. Were they Control, a flag by tags would be many clusters, and UTS #51 §1.4.5/prose-24 wouldn't hold |
| Numeric, table 4 | the characters whose Line_Break is Numeric | the other decimal digits as well: 80 of them have another class there, as the fullwidth digits U+FF10 to U+FF19, which are ID, and those of Balinese, Javanese, Cham, Brahmi, Dives Akuru, Kawi and Gurung Khema, which are AS |
| Format, table 4 | the format characters but for two, in a row above Numeric | without the twelve whose Line_Break is Numeric, U+0600 to U+0605, U+06DD, U+0890, U+0891, U+08E2, U+110BD and U+110CD, which are numbers |

Table 3, for Word_Break, has the last two right: its row Numeric names the decimal digits, and its row Format leaves out what has Prepend in Grapheme_Cluster_Break, which these twelve have.

**What the transcription does.** The values are those of the files, and `cargo xtask gen --check` holds them to the rows as they would have to be (`unicode-tables`, `derive.rs`). `Unicode.BreaksTest.clusters_by_table_2` and `sentences_by_table_4` say both of every code point.

**What engines do.** ICU, by which browsers find clusters and sentences, makes its data of the files. What an engine gives for these characters isn't asked yet: that is the work of the suites for breaks.

**Known elsewhere.** Not searched yet.
