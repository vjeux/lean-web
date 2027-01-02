# The features of a script, one by one and all together

**Clause**: “Developing OpenType Fonts for Standard Scripts”, “… for Thaana Script” and “… for Lao Script”, as Microsoft's pages about OpenType 1.9.1 have them: “Shaping with OTLS” and “Features”, and “Character composition and decomposition” of the first and the third page. Beside them the page of the feature `ccmp`.

**What the text says.**

> Each feature is applied, one by one, to the appropriate glyphs in the syllable and OTLS processes them. Uniscribe makes as many calls to the OTL Services as there are features.

And there is “a fixed order for executing features within a run of text”, which “is achieved by calling features one-by-one in the standard order listed below”. For standard scripts that is `ccmp`, `liga`, `clig`, then `dist`, `kern`, `mark`, `mkmk`; for Thaana `kern`, `mark`; for Lao `ccmp`, then `kern`, `mark`, `mkmk`. `ccmp` “is implemented before any other features”, and its own page has it “as the first feature processed”.

**The problem.** The chapter about the common formats leaves a client the choice: “An application may process lookups for multiple features simultaneously. In this case, the list of lookups is the union of lookups referenced by all of those features, and these are all processed in their lookup list order.” The three pages don't.

**Fonts.** Each has the lookups in this order, and the glyphs `x` with 500 units, `y` with 600 and three others without a character, which are as wide as the number says. The names are those of `subprojects/fonts/tests/sentences/`.

| Font and text | By the pages | In all three browsers |
|---|---|---|
| `liga` x y → 250; `ccmp` x → 100. Text x y (`composition-before-a-ligature`) | 700 | 250 |
| `liga` 100 y → 250; `ccmp` x → 100. Text x y (`a-ligature-of-what-composition-gives`) | 250 | 700 |
| `clig` x y → 100; `liga` x y → 250. Text x y (`standard-ligatures-before-contextual-ones`) | 250 | 100 |
| `locl` x → 250; `ccmp` x → 100. Text x (`composition-before-localized-forms`) | 100 | 250 |
| `dlig` x y → 250; `ccmp` x → 100. Text x y with `dlig` (`composition-before-a-feature-that-is-asked-for`) | 700 | 250 |
| `mark` puts a mark on x at (300, 400); `kern` moves the mark by (100, 200) (`kerning-before-an-attachment`) | the mark at (300, 400), for the last lookup counts | at (400, 600) |

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 apply the lookups of all features in the order of the font, whatever features they are of, in `GSUB` and in `GPOS`. All three shape with HarfBuzz, and the WebKit is the build for Linux; CoreText, with which Safari shapes on Apple's systems, was not asked. WebKit puts marks at other heights in the last row (`docs/disagreements.md`), and at the same place across the line.

**What the transcription does.** The same as the browsers: `Fonts.Script.together`, and `Fonts.Shaping.positions` for `GPOS`. Two lookups of one feature keep the order of the font, as the pages say, too.

**What is not settled.** Microsoft has 21 more pages about scripts. None of them was held to the browsers yet, and until that is done their models keep the order of the page.

**Known elsewhere.** Not searched yet.
