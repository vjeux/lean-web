# License of the files in this directory

These files are about ISO/IEC 9899:2024, “Information technology — Programming languages — C”. Its copyright is that of ISO, which sells it, and nothing of the text is here: no sentence, no table and no figure.

`marks.txt` says for each unit of the text, by its name, which definition of this project does what it says, or why it needs nothing, with a number that is computed from its words. `readings.txt` says who has read which of them. `joined.txt` and `annex-j.txt` say where our Lean has what the lists of Annex J name, by their numbers there. All of them are this project's own work, under the MIT license of the repository.

To read the units beside their marks, run `cargo xtask coverage --show iso9899 6.5`, which takes the words from your own copy of the text.
