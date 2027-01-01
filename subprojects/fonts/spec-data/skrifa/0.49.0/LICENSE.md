# Copyright and license of what follows skrifa

Parts of `subprojects/fonts` follow source files of [skrifa](https://github.com/googlefonts/fontations) 0.49.0 and of `read-fonts` 0.46.0, which it reads fonts with. Chromium draws text with them. `external.toml` pins both.

The changes: what follows these files is written anew in Lean, with names and words of its own. No source file of these crates is in this repository. Comments in `skrifa` name FreeType's source for what it does, so the notice of FreeType, in `spec-data/freetype/`, stands for these parts as well.

## Which parts follow which files

Nobody noted the lines. So the last column says how it is known.

| Part of `subprojects/fonts/` | Files of the crates | How it is known |
|---|---|---|
| `lean/Fonts/Cff/Scaled.lean`: how the numbers of a FontMatrix are scaled, step by step | `transform.rs` and `num.rs`, which are in `read-fonts/src/ps/` | named in the module |
| In parts, what is rounded between a table and a point: `lean/Fonts/Outline.lean`, `Glyph.lean`, `Variations/Region.lean`, `Variations/Store.lean`, `TrueType/Exact.lean`, `Cff/Charstring.lean`, `Cff/Table.lean`, `Run/Glyphs.lean` | "skrifa's `glyf`, `gvar` and `charstring`"; by these names that is `skrifa/src/outline/glyf/`, `read-fonts/src/tables/gvar.rs` and `read-fonts/src/ps/charstring.rs` | recorded in commit c33ebd11, which has the words in quotation marks and changed these modules; the paths are inferred |
| `wholeAt` in `lean/Fonts/Metrics.lean` | the function `metric_delta`, which is in `read-fonts/src/tables/mvar.rs` | recorded in commit b7b66492, which names the function; the path is inferred |
| `lean/Fonts/Interpreter/Engine/Run.lean`, `Points.lean`, `Numbers.lean` and `Fit.lean` | `skrifa/src/outline/glyf/hint/` | inferred |
| The root of a number in `lean/Fonts/Cff/Charstring.lean` | not recorded | a comment says what skrifa does; commit 6665c09a says that it was compared, and not whether it was read |
| The fields of `Fonts.Incremental.Client` | `incremental-font-transfer` 0.10.0 of the same project | commit f2609863 says that they were compared with it, and not whether it was read |

## The license

These crates, and `incremental-font-transfer`, are licensed under the MIT license or the Apache License, Version 2.0, at one's own choice, each with the same two files. They are used here under the MIT license:

```
Copyright (c) 2019 Fontations Developers

Permission is hereby granted, free of charge, to any
person obtaining a copy of this software and associated
documentation files (the "Software"), to deal in the
Software without restriction, including without
limitation the rights to use, copy, modify, merge,
publish, distribute, sublicense, and/or sell copies of
the Software, and to permit persons to whom the Software
is furnished to do so, subject to the following
conditions:

The above copyright notice and this permission notice
shall be included in all copies or substantial portions
of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF
ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED
TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A
PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT
SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY
CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION
OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR
IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER
DEALINGS IN THE SOFTWARE.
```
