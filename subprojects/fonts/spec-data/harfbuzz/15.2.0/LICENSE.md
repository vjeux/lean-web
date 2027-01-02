# Copyright and license of what follows HarfBuzz

Parts of `subprojects/fonts` follow source files of [HarfBuzz](https://github.com/harfbuzz/harfbuzz) 15.2.0, which Chromium, Firefox and WebKit shape text with: commit `ed51d202cfd0c29372d3ee056eb0dc715688a410`, as `external.toml` pins it.

The changes: what follows these files is written anew in Lean and Rust, with names and words of its own. No source file of HarfBuzz is in this repository.

## Which parts follow which files

Nobody noted the lines. So the last column says how it is known.

| Part of `subprojects/fonts/` | Files of HarfBuzz | How it is known |
|---|---|---|
| What the parts of a fraction get: `fractionParts` in `lean/Fonts/Layout/Profile.lean`, where `lean/Fonts/Layout/Shape.lean` asks for it, and `hasFractions` in `lean/Fonts/Layout/HarfBuzz.lean` | `src/hb-ot-shape.cc` | recorded in commit ce736fb2 |
| Of `Fonts.Layout.HarfBuzz`: where a lookup goes on behind a context, what it does with a ligature of one glyph, and which marks make a sequence in `GPOS` (`lean/Fonts/Layout/Substitute.lean`, `lean/Fonts/Layout/Match.lean`) | `src/hb-ot-layout-gsubgpos.hh`, `src/OT/Layout/GSUB/Ligature.hh` | named in the modules; who wrote them read these files on Jan 2 2027, and `hb-ot-layout.hh`, `hb-buffer.cc`, `Sequence.hh` and those of `src/OT/Layout/GPOS/` for what had been found by asking before |
| `lean/Fonts/Cff/Table.lean`: how far the variation store of `CFF2` goes | `src/hb-subset-cff2.cc` | named in the module |
| `has_bounds` in `crates/fonts-check/src/colors.rs` | `src/hb-paint-bounded.hh` | named in the program |
| `LineChoice.harfBuzz` in `lean/Fonts/Metrics.lean` | not recorded | a row of `docs/disagreements.md` says "read" of one part of it |

Commit 0d3776b3, which brought the first thirteen modules of `lean/Fonts/Layout/`, `HarfBuzz.lean` among them, says that there are 77 choices of HarfBuzz, "each found by running it; none of its code is here". But for ce736fb2 no commit names a file of HarfBuzz for the choices that came later, and nothing else records how they were found. `lean/Fonts/Color/Paint.lean` says what HarfBuzz does with the box of another glyph and with a palette, and nothing records whether that was read or asked.

## Copyright notices of these files

Copyright © 2009,2010 Red Hat, Inc. Copyright © 2010,2011,2012 Google, Inc.: `hb-ot-shape.cc`.

Copyright © 2018 Adobe Inc.: `hb-subset-cff2.cc`.

Copyright © 2022 Behdad Esfahbod: `hb-paint-bounded.hh`.

## The license

```
HarfBuzz is licensed under the so-called "Old MIT" license.  Details follow.
For parts of HarfBuzz that are licensed under different licenses see individual
files names COPYING in subdirectories where applicable.

Copyright © 2010-2022  Google, Inc.
Copyright © 2015-2020  Ebrahim Byagowi
Copyright © 2019,2020  Facebook, Inc.
Copyright © 2012,2015  Mozilla Foundation
Copyright © 2011  Codethink Limited
Copyright © 2008,2010  Nokia Corporation and/or its subsidiary(-ies)
Copyright © 2009  Keith Stribley
Copyright © 2011  Martin Hosken and SIL International
Copyright © 2007  Chris Wilson
Copyright © 2005,2006,2020,2021,2022,2023  Behdad Esfahbod
Copyright © 2004,2007,2008,2009,2010,2013,2021,2022,2023  Red Hat, Inc.
Copyright © 1998-2005  David Turner and Werner Lemberg
Copyright © 2016  Igalia S.L.
Copyright © 2022  Matthias Clasen
Copyright © 2018,2021  Khaled Hosny
Copyright © 2018,2019,2020  Adobe, Inc
Copyright © 2013-2015  Alexei Podtelezhnikov

For full copyright notices consult the individual files in the package.


Permission is hereby granted, without written agreement and without
license or royalty fees, to use, copy, modify, and distribute this
software and its documentation for any purpose, provided that the
above copyright notice and the following two paragraphs appear in
all copies of this software.

IN NO EVENT SHALL THE COPYRIGHT HOLDER BE LIABLE TO ANY PARTY FOR
DIRECT, INDIRECT, SPECIAL, INCIDENTAL, OR CONSEQUENTIAL DAMAGES
ARISING OUT OF THE USE OF THIS SOFTWARE AND ITS DOCUMENTATION, EVEN
IF THE COPYRIGHT HOLDER HAS BEEN ADVISED OF THE POSSIBILITY OF SUCH
DAMAGE.

THE COPYRIGHT HOLDER SPECIFICALLY DISCLAIMS ANY WARRANTIES, INCLUDING,
BUT NOT LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND
FITNESS FOR A PARTICULAR PURPOSE.  THE SOFTWARE PROVIDED HEREUNDER IS
ON AN "AS IS" BASIS, AND THE COPYRIGHT HOLDER HAS NO OBLIGATION TO
PROVIDE MAINTENANCE, SUPPORT, UPDATES, ENHANCEMENTS, OR MODIFICATIONS.
```
