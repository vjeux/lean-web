# Features that a script requires, and that everybody can turn off

**Clause**: “Developing OpenType Fonts for Standard Scripts”, “… for Thaana Script” and “… for Lao Script”, as Microsoft's pages about OpenType 1.9.1 have them: the table under “Features”.

**What the text says.** The page about standard scripts explains the column “Required”:

> In the table below, required means that the feature will be applied during the shaping process and cannot be suppressed by the application where the text is being rendered.

It has a cross at `dist`, `mark` and `mkmk`. Thaana's has one at `mark`, and Lao's at `ccmp`, `mark` and `mkmk`. The sentence is on the first page alone, and the column on all three.

**The problem.** A page of the web can turn off every feature, with `font-feature-settings` or in an `@font-face`. CSS Fonts 4 says of the features that are on by default, and `ccmp`, `mark` and `mkmk` are among them: “Individual features are only disabled when explicitly overridden by the author”.

**Fonts.** The names are those of `subprojects/fonts/tests/sentences/`.

| Font and text | By the pages | In all three browsers |
|---|---|---|
| `mark` puts a mark on a letter at (300, 400). With `"mark" 0` (`attaching-marks-cannot-be-turned-off`, all three pages) | the mark is there | the mark is where the letter ends |
| `mkmk` puts a mark on another one. With `"mkmk" 0` (`attaching-marks-to-marks-cannot-be-turned-off`, standard scripts and Lao) | the mark is there | it is not, and WebKit has the first mark at another height (`docs/disagreements.md`) |
| `dist` makes a letter 30 units wider. With `"dist" 0` (`distances-cannot-be-turned-off`, standard scripts) | 530 | 500 |
| `ccmp` puts a glyph with 100 units for a letter. With `"ccmp" 0` (`composition-cannot-be-turned-off`, Lao) | 100 | 500 |

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 apply none of them then, and `kern`, which has no cross, neither. All three shape with HarfBuzz, and the WebKit is the build for Linux; CoreText was not asked.

**What the transcription does.** The same: what somebody turns off is off (`Fonts.Font.layout`). A feature with a cross is on as long as nobody says anything of it.

**Known elsewhere.** Not searched yet.
