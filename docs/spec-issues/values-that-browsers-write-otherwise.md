# Values that every browser writes otherwise than CSSOM says

- **Standard**: CSS Object Model (Working Draft of Aug 26 2021) §6.7.2, “serialize a CSS component value” and “serialize a CSS value”.
- **Places and what all three browsers do instead**, each asked with the page `tests/profiles/css/declarations`:
  1. An angle and a frequency have their unit “in canonical form”, a time is “The time in seconds serialized as per `<number>` followed by the literal string "s"”, and a resolution is one “in dots per CSS pixel”. A declared value keeps its author's unit in all three: `transition-duration: 100ms`, `rotate: 1turn`, `image-set("a" 96dpi)`.
  2. An address is “The absolute-URL string serialized as URL”. All write it as its author did: `url("a.png")`. An open question of the text's editors is about that, `serializing-css-values/requirement-5`.
  3. A number has “the shortest form possible”, and `.5` is shorter than `0.5`. All write the 0.
  4. “If component values can be omitted or replaced with a shorter representation without changing the meaning of the value, omit/replace them.” `counter-increment: a` and `counter-increment: a 1` are the same, and all write the number.
  5. The same sentence asks for nothing of what a string has in it. All write the commands of a path anew, each with its letter and with one space in front of each number: `path("M0,0 1,1")` is `path("M 0 0 L 1 1")`.
- **Here**: as the browsers.
- **Profiles**: all.
- **Tests**: the suite `css`, `declarations/…`.
- **Reported upstream**: no.
