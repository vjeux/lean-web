# Copyright and license of what is taken from the crate `image`

`crate` in `Images.Bmp.Browser`, and what `Reader.crate` stands for there, are ported from [`image`](https://github.com/image-rs/image) 0.25.10 with the patches that Chromium 159.0.8154.112 has for it, with which it reads bitmaps: from `src/codecs/bmp/decoder.rs`.

The changes: they are written in Lean, on values that do not change, and have only what a page can see of a file: its picture, its frames with their times, and its size.

They are under the notice and license below, and not under the MIT license of the rest of the repository. The crate can be had under the MIT license or under the Apache license 2.0; here it is the first one.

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
