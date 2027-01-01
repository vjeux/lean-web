# Copyright and license of what is taken from the crates `png` and `fdeflate`

These parts of the repository are ported from [`png`](https://github.com/image-rs/image-png) 0.18.1 and [`fdeflate`](https://github.com/image-rs/fdeflate) 0.3.7, with which Chromium 159.0.8154.112 reads PNG files:

- `Images.Png.Browser.Shown`: `isInside`, `Crate` with its functions, `imageRun`, and what `inflate` and `Colors` do for Chromium, from `src/decoder/stream.rs`, `src/decoder/mod.rs`, `src/decoder/unfiltering_buffer.rs` and `src/common.rs`; `givenBefore`, from `src/decompress.rs` of `fdeflate`;
- `Images.Png.Browser.Embedded`: `crateProfile?`, from `src/decoder/stream.rs`;
- `Images.Png.Browser.Frames`: `dataRun`, `Run.isPassed`, `Crate.toNext` and `moreFrames`, from `src/decoder/mod.rs`, `src/decoder/read_decoder.rs` and `src/decoder/stream.rs`.

The changes: they are written in Lean, on values that do not change, and have only what a page can see of a file: its picture, its frames with their times, and its size.

They are under the notices and licenses below, and not under the MIT license of the rest of the repository. Both crates can be had under the MIT license or under the Apache license 2.0; here it is the first one.

## `png`

Copyright (c) 2015 nwin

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

## `fdeflate`

MIT License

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
