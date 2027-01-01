# Copyright and license of what is taken from qcms

These parts of the repository are ported from [qcms](https://github.com/mozilla-firefox/firefox/tree/FIREFOX_162_0_2_RELEASE/gfx/qcms), the color module of Firefox, as it is in Firefox 162.0.2:

- `lean/Raster/Color/Qcms/Curve.lean`, from `src/transform_util.rs`;
- `lean/Raster/Color/Qcms/Profile.lean`, from `src/iccread.rs`, `src/matrix.rs` and `src/transform.rs`;
- `lean/Raster/Color/Qcms/Transform.lean`, from `src/chain.rs`, `src/transform.rs`, `src/transform_avx.rs` and `src/transform_sse2.rs`.

The changes: they are written in Lean, on values that do not change, and without what only makes them faster.

They are under the notice and license below, and not under the MIT license of the rest of the repository.

qcms
Copyright (C) 2009-2024 Mozilla Corporation
Copyright (C) 1998-2007 Marti Maria

Permission is hereby granted, free of charge, to any person obtaining 
a copy of this software and associated documentation files (the "Software"), 
to deal in the Software without restriction, including without limitation 
the rights to use, copy, modify, merge, publish, distribute, sublicense, 
and/or sell copies of the Software, and to permit persons to whom the Software 
is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in 
all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, 
EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO 
THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND 
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE 
LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION 
OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION 
WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
