# Equivalent texts of Balinese by UAX #9

**Clause**: UAX #9, version 17.0.0, §3.2, the paragraph on canonical equivalence (`3.2/prose-5` in `cargo xtask coverage --sentences`). The words of the text are not here (spec 003 FR14).

By the annex two texts that are canonically equivalent are seen in the same order, which will stay so. With the data of 17.0.0 that isn't so for three vowel signs of Balinese, U+1B3B, U+1B3D and U+1B43. They are of the type L, and the first parts that they are made of, U+1B3A, U+1B3C and U+1B42, are NSM. So behind a letter of Hebrew the one is at level 0, while the other begins at the level of the letter, 1. In 18.0.0 the three first parts are of the type L, and no character differs any more.

**A text.** U+05D0 U+1B3B and U+05D0 U+1B3A U+1B35, which are canonically equivalent.

**What the Lean does.** It has the types of each version. `Unicode.Bidi.types_of_equivalent_texts` proves the invariant for every character with a canonical decomposition, in 18.0.0 without an exception and in 17.0.0 but for these three, with the levels of the text above in both versions.

**What engines do.** Not asked. Chromium 159, Firefox 162 and WebKit 2413 have the data of 17.0.0.

**Known elsewhere.** Unicode changed the types in 18.0.0; the annex's list of changes doesn't name it. Not searched further.
