# Copyright and license of what is taken from Little CMS

These parts of the repository are ported from [Little CMS](https://github.com/mm2/Little-CMS) 2.16, the color module that WebKit has on Linux:

- `lean/Raster/Color/Lcms/Curve.lean`, from `src/cmsgamma.c`, `src/cmsintrp.c` and `src/lcms2_internal.h`;
- `lean/Raster/Color/Lcms/Stage.lean`, from `src/cmslut.c`, `src/cmsintrp.c`, `src/cmsmtrx.c` and `src/cmspcs.c`;
- `lean/Raster/Color/Lcms/Profile.lean`, from `src/cmsio0.c`, `src/cmsio1.c` and `src/cmstypes.c`;
- `lean/Raster/Color/Lcms/Transform.lean`, from `src/cmscnvrt.c`, `src/cmsopt.c`, `src/cmsxform.c`, `src/cmspack.c`, `src/cmsvirt.c` and `src/cmswtpnt.c`.

The changes: they are written in Lean, on values that do not change, and have only what WebKit asks for: bytes of red, green and blue to bytes of sRGB.

They are under the notice and license below, and not under the MIT license of the rest of the repository.

Copyright (c) 1998-2023 Marti Maria Saguer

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
