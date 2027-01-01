# Copyright and license of what follows Skia in `subprojects/fonts`

One program of `subprojects/fonts` follows source files of [Skia](https://skia.googlesource.com/skia) at `9512aca3e71f1f5b9d8148e3936b43e7213d3c91` (milestone 159), which the Chromium in `external.toml` is built from. What `subprojects/raster` has of it is in the notice there.

The changes: it is written anew in C, and prints what would be drawn in place of drawing it. No source file of Skia is in this repository.

## Which parts follow which files

Nobody noted the lines. So the last column says how it is known.

| Part of `subprojects/fonts/` | Files of Skia | How it is known |
|---|---|---|
| `crates/fonts-check/src/freetype_driver.c`: how it goes over the paints of a color glyph, and finds their bounds | `src/ports/SkFontHost_FreeType_common.cpp` | named in the program |
| The same: that a glyph with a clip box is drawn without asking for its bounds | `src/ports/SkFontHost_FreeType.cpp` | read on Jan 1 2027 by who wrote it; no commit says so |
| The same: which strike a picture comes from | `src/ports/SkFontHost_FreeType.cpp` | inferred; the program says "as Skia chooses it", without a file |

`docs/disagreements.md` says in our words what Skia makes of skrifa's paints, which was read in `src/ports/SkTypeface_fontations.cpp` and in `src/ports/fontations/`; no program follows that.

## Copyright notices of these files

Copyright 2006-2012 The Android Open Source Project. Copyright 2012 Mozilla Foundation: `SkFontHost_FreeType_common.cpp`.

Copyright 2006 The Android Open Source Project: `SkFontHost_FreeType.cpp`.

## The license

```
Copyright (c) 2011 Google Inc. All rights reserved.

Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the following conditions are
met:

  * Redistributions of source code must retain the above copyright
    notice, this list of conditions and the following disclaimer.

  * Redistributions in binary form must reproduce the above copyright
    notice, this list of conditions and the following disclaimer in
    the documentation and/or other materials provided with the
    distribution.

  * Neither the name of the copyright holder nor the names of its
    contributors may be used to endorse or promote products derived
    from this software without specific prior written permission.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
"AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
OWNER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
(INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
```
