# Slips in the text of GLSL ES 3.00

**Clause**: the Khronos Group's text of GLSL ES 3.00, document revision 6 of Jan 29 2016; the places are in the table.

Each of these places contradicts another one of the same text, or can't be followed as it is written. Its words may not be copied here, so the table says in other words what stands there.

| Place | What it says | Why that is a slip | What is read |
|---|---|---|---|
| §4.5.1, the row for `pow(x, y)` in the table of errors | The error is that of 2 to the power of *x* times the logarithm of *y* | §8.2 has `pow(x, y)` as *x* to the power of *y*, and for that the two change places | 2 to the power of *y* times the logarithm of *x* |
| §7.3, the comment in front of the constants | The values beside them are the least that each constant can have | One of them is a minimum, −8 for the least offset of a texel, and there an implementation can have less | the least or, for that one, the greatest value |
| §6.1.1, the syntax of a prototype; §9's grammar | The type of a parameter can be the definition of a structure | Issue 12.10 decides that no structure is declared in the parameters of a function | That it is an error |
| §8.1, the values of `acos` | They go from 0 to *p* | No *p* is there; the letter is that of π in another font, and the other functions of the section have π | from 0 to π |
| §10.3, error S0040 | A function whose return type isn't `void` has a value to return on each way through it | Issue 12.34 asks whether that is an error, and decides that it isn't: the value is undefined | What all browsers do: one `return` with a value is there ([DIFFERENCES.md](../../DIFFERENCES.md#glsl-es-300)) |
| §11, the order in which types are packed | An array of `mat` without a number stands between those of `mat4` and a single `mat4` | There is no such type, and the arrays before it have 4 and 3 elements | an array of `mat4` with 2 elements |

**What the transcription does.** What the last column says: `Shaders.Glsl.numberFunction` for `pow`, `Shaders.Glsl.typeOf` and `Shaders.Glsl.fits` for the others need nothing more, and the program's own values of §7.3 are those of the text.

**What others do.** Chromium 159.0.8154.112, WebKit 27.2 and Firefox 162.0.2 compute `pow` as §8.2 says, in the examples of that section, run on Jan 2 2027.

**Known elsewhere.** Not searched yet.
