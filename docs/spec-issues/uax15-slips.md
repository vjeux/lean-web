# Slips in UAX #15

**Clause**: UAX #15, version 18.0.0; the places are in the table, by the heading and the number of the sentence or the table under it.

These places say something that the definitions, the data or a table of the same annex excludes. None of them is a step of an algorithm, so a run takes none of them. The words of the text are not here (spec 003 FR14). One more place, table 9, has a page of its own, [quick-check-of-marks](quick-check-of-marks.md).

| Place | What it has | What the definitions or the data give |
|---|---|---|
| §1.1, table-1, the last row | The same character on both sides, U+03A9, for a singleton and the one that it is equivalent to | The singleton is U+2126. It is also the only one of the four rows that would be true of any character |
| §1.1, table-2, the row of fractions | A solidus between the two digits | U+2044. U+00BC and the three ASCII characters are not equivalent at all |
| §1.2/prose-20, and §7, the first item of goal 2 | NFC keeps every character that only the compatibility mappings decompose | Two of them compose with an accent behind them: U+017F with a dot above is U+1E9B, and U+00A8 with an acute is U+0385. There are twelve such pairs. NFD keeps them all |
| §1.2/prose-22 | No form makes such a character that wasn't in the text | U+1E9B and U+0385 are ones, and NFC makes them as above |
| heading-23/prose-1, the last sentence | Every form keeps a Hangul syllable | NFC and NFKC do. NFD and NFKD take it apart, as the last row of tables 7 and 8 has it |
| §7, the second item of goal 2 and what stands under it | What NFC changes in a text without combining characters are only composition exclusions | The conjoining jamo U+1100 and U+1161 are no combining characters (D52) and no exclusions, and NFC makes one syllable of them |
| §9, data-2 and prose-6 | The sample of the file has NFD_Quick_Check beside U+F900, and the sentence below it says what it has for NFC_Quick_Check | The file has both properties for these characters, and the value is No for each. The line that the sentence means is the other one |
| §9.1/prose-9 | An a with a breve fulfills all conditions but the fifth, and one with an ogonek fulfills the five | The first one misses the fourth, too: it composes with a grave or an acute accent, a hook and a tilde behind it |
| §10/prose-17, the last sentence | A process that preserves a canonical form respects canonical equivalence | That is so of texts that are in the form. What such a process does with others is open: one that gives `a` for U+212B and leaves every other text preserves NFC, and gives two texts that aren't equivalent for U+212B and U+00C5. What does follow is that a normalization in front of a process makes it respect canonical equivalence |

**A program.** It is in `tests/profiles/places-of-uax15.js`, a line for each place that a program can show.

**What the transcription does.** The definitions, with the data of the Character Database. What is so instead is proved or computed in `Unicode.NormalizationTest` (`canonical_examples`, `weaker_examples`, `compatibility_composites_in_nfc`, `syllables_are_decomposed`, `jamo_are_no_marks`, `values_of_the_sample`, `breve_is_not_stable`, `preserving_is_not_respecting`), and for every text in `Unicode.Database` (`mem_nfd_of_mem`, `not_mem_of_isCompatibilityDecomposable`, `same_of_equivalent`, `respects_behind_normalize`).

**What engines do.** All three do as the definitions say: Node 26.15.1 (V8 14.6), SpiderMonkey 162.0.2 and JavaScriptCore 331672 were run.

**Known elsewhere.** Not searched yet.
