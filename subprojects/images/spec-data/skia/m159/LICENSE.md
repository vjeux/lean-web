# Copyright and license of what is taken from Skia

These parts of the repository are ported from [Skia](https://skia.googlesource.com/skia) at `9512aca3e71f1f5b9d8148e3936b43e7213d3c91` (milestone 159), which is what the Chromium in `external.toml` is built from:

- `Images.Browser.Chromium`: when a decoder changes colors, from `src/codec/SkCodec.cpp`;
- `Images.Exif`: `Values.first` and `Values.of?`, from `rust/exif/exif_parse.rs`;
- `Images.Jpeg.Exif.inChromium`, and which parts of an ICC profile count in `Images.Jpeg.Browser`, from `src/codec/SkJpegMetadataDecoderImpl.cpp`;
- `Images.Png.Browser.Order`: with which frame each one begins, from `src/codec/SkCodec.cpp`;
- `Images.Png.Browser.Chromium`: what becomes of what the crate `png` reads, from `src/codec/SkPngRustCodec.cpp` and `src/codec/SkPngCodecBase.cpp`, how bright the brightest light of a picture is, from `src/codec/SkHdrAgtm.cpp`, and `overPipeline`, from `src/opts/SkRasterPipeline_opts.h`;
- `overRow` in `Images.Png.Browser.Firefox`, from `src/opts/SkBlitRow_opts.h`, which Firefox has too;
- `Images.Gif.Browser.Chromium`: what becomes of what Wuffs reads, from `src/codec/SkWuffsCodec.cpp` and `src/codec/SkCodec.cpp`;
- `Images.Bmp.Browser.Chromium`: what becomes of a bitmap behind its decoder, from `src/codec/SkBmpRustCodec.cpp`.

The changes: they are written in Lean, on values that do not change, and have only what a page can see of a file: its picture, its frames with their times, and its size.

They are under the notice and license below, and not under the MIT license of the rest of the repository.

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
