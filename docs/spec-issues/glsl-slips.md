# Places of GLSL ES that Khronos's tests see otherwise

**Clause**: the OpenGL ES Shading Language 1.00.17 and 3.00.6, as WebGL 1.0 and WebGL 2.0 take them; the places are in the table. Khronos's terms don't let us quote the two texts, so the table says what stands there.

| | Place | What the text has | The problem | What is read |
|---|---|---|---|---|
| 1 | GLSL ES 1.00 §3.4, names of macros | It keeps all names with two underscores beside each other for macros of later versions, and doesn't say whether it is an error to define one | The same section keeps the names that begin with `GL_` in the same way, and there it is an error. GLSL ES 3.00 §3.5 tells the two apart: the first is a convention, and only the second an error | As in GLSL ES 3.00: no error |
| 2 | GLSL ES 3.00 §3.5 and 1.00 §3.4, `__LINE__` | It is a number for the line that it stands in | In the body of a macro it stands in no line of the source that is left, and the arguments can go over several lines. C++, to which both sections refer, leaves it open too (16.3.4, 16.8) | The line of the parenthesis that ends the arguments, and for a macro without arguments the line of its name |
| 3 | GLSL ES 3.00 §3.8, the words that are kept for later | It has `image1D` and `image2D`, and both with `Array` | `image1DShadow`, `image2DShadow`, `image1DArrayShadow` and `image2DArrayShadow` aren't among them, and every other kind of sampler has such a pair | They are reserved too |

**What the transcription does.** `Shaders.Glsl.define`, `Shaders.Glsl.expand` and `Shaders.Glsl.reserved` do what is read, and name this page.

**What others do.** The conformance suite of WebGL (KhronosGroup/WebGL at 2b9666b8, of Dec 23 2026) asks for all three, in `sdk/tests/deqp/data`: `identifier_with_double_underscore` in `gles2/shaders/preprocessor.test`, `line_2` in both files `preprocessor.test`, and the group `reserved_keywords` in `gles3/shaders/keywords.test`. The browsers aren't asked yet.

**Known elsewhere.** Not searched yet.
