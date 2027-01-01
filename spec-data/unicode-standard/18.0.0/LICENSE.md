# What is here of the third chapter of the Unicode Standard

The files in this directory were written for this project. None of them has words of the text that they are about, [The Unicode Standard, chapter 3](https://www.unicode.org/versions/Unicode18.0.0/), Conformance, version 18.0.0:

- `marks.txt` says of each sentence that was looked at what makes it true here, or that it asks for nothing. A sentence is named by the heading that it is under and its number there, and under each mark is a number that is made of its words.
- `dictionary.txt` and `missing.txt` are written by a tool, and have nothing here.

That is by [spec 003](../../../specs/003-repository-and-tooling/spec.md) (FR14, DEC-9). `cargo xtask fetch unicode-standard` gets the text itself from its publisher; Unicode's terms of use apply to it (https://www.unicode.org/copyright.html).
