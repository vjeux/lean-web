# What is here of UAX #15's text

The files in this directory were written for this project. None of them has words of the text that they are about, [UAX #15](https://www.unicode.org/reports/tr15/), Unicode Normalization Forms, version 18.0.0:

- `marks.txt` says of each sentence that was looked at what makes it true here, or that it asks for nothing. A sentence is named by the heading that it is under and its number there, and under each mark is a number that is made of its words.
- `phrasebook.txt` names the lists that are no steps of an algorithm.
- `sentences.txt` says of each sentence of a paragraph with several what it rests on, by numbers only.
- `dictionary.txt` and `missing.txt` are written by a tool, and have nothing here.

That is by [spec 003](../../../specs/003-repository-and-tooling/spec.md) (FR14, DEC-9). `cargo xtask fetch uax15` gets the text itself from its publisher; Unicode's terms of use apply to it (https://www.unicode.org/copyright.html).
