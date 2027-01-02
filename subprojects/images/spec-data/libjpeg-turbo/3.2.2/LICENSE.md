# Copyright and license of what is taken from libjpeg-turbo

These modules are ported from [libjpeg-turbo](https://github.com/libjpeg-turbo/libjpeg-turbo) 3.2.2:

- `Images.Jpeg.Libjpeg.Reader`, from `src/jdmarker.c` and `src/jdapimin.c`;
- `Images.Jpeg.Libjpeg.Coders`, from `src/jdhuff.c`, `src/jdhuff.h`, `src/jdphuff.c`, `src/jdarith.c`, `src/jaricom.c` and `src/jutils.c`;
- `Images.Jpeg.Libjpeg.Scans`, from `src/jdinput.c`, `src/jdmaster.c`, `src/jdapistd.c`, `src/jdcoefct.c`, `src/jddiffct.c`, `src/jdlossls.c`, `src/jlossls.h`, `src/jdhuff.c`, `src/jdlhuff.c`, `src/jdphuff.c`, `src/jdarith.c`, `src/jstdhuff.c`, `src/jdsample.c` and `src/jdcolor.c`;
- `Images.Jpeg.Libjpeg.Samples`, from `src/jidctint.c` and `src/jdmaster.c`, and what the instructions of a processor do otherwise, from `simd/x86_64/jidctint-sse2.asm` and `simd/x86_64/jidctint-avx2.asm`;
- `Images.Jpeg.Libjpeg.Colors`, from `src/jdsample.c`, `src/jdcolor.c`, `src/jdcolext.c` and `src/jdmainct.c`;
- `Images.Jpeg.Libjpeg.Shown`, from `src/jdcoefct.c`, `src/jddiffct.c`, `src/jdlossls.c`, `src/jdsample.c` and `src/jdapistd.c`;
- `Images.Jpeg.Libjpeg.Page`: when a picture is there that is not whole, from `src/jdapistd.c`, `src/jdcoefct.c` and `src/jdmainct.c`;
- `Images.Jpeg.Browser`: how a profile is put together from its segments, from `src/jdicc.c`.

**This software is based in part on the work of the Independent JPEG Group.**

**The changes to the original files:** nothing of them is here as it was. Their functions are written in Lean, on values that do not change, in seven modules by what they do, and for profiles in an eighth. What compresses is left out, and so are smaller pictures, other forms of colors than one byte or two for each sample, dithering, the cropping of a picture, and what only makes them faster. A row of an image has room only when something comes for it. `Images.Jpeg.Libjpeg.Numbers` is not from there.

They are under the licenses of libjpeg-turbo, and not under the MIT license of the rest of the repository: that of the Independent JPEG Group, whose `README.ijg` stands [beside this page](README.ijg) as it is in libjpeg-turbo, and for what is from `simd/` the one at the end of this page. libjpeg-turbo says of its licenses:

> libjpeg-turbo Licenses
> ======================
>
> libjpeg-turbo is covered by two compatible BSD-style open source licenses:
>
> - The IJG (Independent JPEG Group) License, which is listed in
>   [README.ijg](README.ijg)
>
>   This license applies to the libjpeg API library and associated programs,
>   including any code inherited from libjpeg and any modifications to that
>   code.
>
> - The Modified (3-clause) BSD License, which is listed below
>
>   This license applies to the TurboJPEG API library and associated programs,
>   [libspng](https://libspng.org) (which is used by cjpeg and djpeg), and the
>   build/test system.
>
>   * The TurboJPEG API library wraps the libjpeg API library, so in the context
>     of the overall TurboJPEG API library, both the terms of the IJG License and
>     the terms of the Modified (3-clause) BSD License apply.
>   * cjpeg and djpeg use libspng, so in the context of those programs, both the
>     terms of the IJG License and the terms of the Modified (3-clause) BSD
>     License apply.
>
>
> Component Licenses
> ==================
>
> Some of libjpeg-turbo's modules and internal dependencies are covered by less
> restrictive licenses, but in the context of libjpeg-turbo as a whole, the terms
> of the less restrictive licenses are subsumed by either the IJG License or the
> Modified BSD License.  (In other words, the terms of the less restrictive
> licenses are satisfied if the terms of the IJG and Modified BSD Licenses are
> satisfied.)
>
> - The libjpeg-turbo SIMD source code and zlib are covered by the
>   [zlib License](https://spdx.org/licenses/Zlib.html), which is subsumed by the
>   IJG License in the context of the cjpeg and djpeg programs and the libjpeg
>   API library.
>
> - Some of the libspng source code is covered by the
>   [PNG Reference Library License v2](https://spdx.org/licenses/libpng-2.0.html),
>   which is subsumed by the IJG License in the context of the cjpeg and djpeg
>   programs and the TurboJPEG API library.
>
> - Most of the libspng source code is covered by the
>   [Simplified (2-clause) BSD License](https://spdx.org/licenses/BSD-2-Clause.html),
>   which is subsumed by the Modified BSD License in the context of the cjpeg and
>   djpeg programs and the TurboJPEG API library.
>
>
> Complying with the libjpeg-turbo Licenses
> =========================================
>
> This section provides a roll-up of the libjpeg-turbo licensing terms, to the
> best of our understanding.  This is not a license in and of itself.  It is
> intended solely for clarification.
>
> 1.  If you are distributing a modified version of the libjpeg-turbo source,
>     then:
>
>     1.  You cannot alter or remove any existing copyright or license notices
>         from the source.
>
>         **Origin**
>         - Clause 1 of the IJG License
>         - Clause 1 of the Modified BSD License
>
>     2.  You must add your own copyright notice to the header of each source
>         file you modified, so others can tell that you modified that file.  (If
>         there is not an existing copyright header in that file, then you can
>         simply add a notice stating that you modified the file.)
>
>         **Origin**
>         - Clause 1 of the IJG License
>
>     3.  You must include the IJG README file, and you must not alter any of the
>         copyright or license text in that file.
>
>         **Origin**
>         - Clause 1 of the IJG License
>
> 2.  If you are distributing only libjpeg-turbo binaries without the source, or
>     if you are distributing an application that statically links with
>     libjpeg-turbo, then:
>
>     1.  Your product documentation must include a message stating:
>
>         This software is based in part on the work of the Independent JPEG
>         Group.
>
>         **Origin**
>         - Clause 2 of the IJG license
>
>     2.  If your binary distribution includes or uses the TurboJPEG API or
>         associated programs, cjpeg, or djpeg, then your product documentation
>         must include the text of the Modified BSD License (see below.)
>
>         **Origin**
>         - Clause 2 of the Modified BSD License
>
> 3.  You cannot use the name of the IJG or The libjpeg-turbo Project or the
>     contributors thereof in advertising, publicity, etc.
>
>     **Origin**
>     - IJG License
>     - Clause 3 of the Modified BSD License
>
> 4.  The authors and distributors do not warrant libjpeg-turbo to be free of
>     defects, nor do we accept any liability for undesirable consequences
>     resulting from your use of the software.
>
>     **Origin**
>     - IJG License
>     - Modified BSD License
>
>
> The Modified (3-clause) BSD License
> ===================================
>
> Copyright (C) 2009-2026 D. R. Commander<br>
> Copyright (C) 2018-2023 Randy <randy408@protonmail.com>
>
> Redistribution and use in source and binary forms, with or without
> modification, are permitted provided that the following conditions are met:
>
> - Redistributions of source code must retain the above copyright notice,
>   this list of conditions and the following disclaimer.
> - Redistributions in binary form must reproduce the above copyright notice,
>   this list of conditions and the following disclaimer in the documentation
>   and/or other materials provided with the distribution.
> - Neither the name of the libjpeg-turbo Project nor the names of its
>   contributors may be used to endorse or promote products derived from this
>   software without specific prior written permission.
>
> THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS",
> AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
> IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE
> ARE DISCLAIMED.  IN NO EVENT SHALL THE COPYRIGHT HOLDERS OR CONTRIBUTORS BE
> LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR
> CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF
> SUBSTITUTE GOODS OR SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS
> INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN
> CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE)
> ARISING IN ANY WAY OUT OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE
> POSSIBILITY OF SUCH DAMAGE.

## The files in `simd/`

Copyright 2009 Pierre Ossman <ossman@cendio.se> for Cendio AB
Copyright (C) 2009, 2016, 2018, 2020, 2024-2025, D. R. Commander.
Copyright (C) 2018, Matthieu Darbois.
Copyright (C) 2018, Matthias Räncker.
Copyright (C) 2023, Aliaksiej Kandracienka.

Based on the x86 SIMD extension for IJG JPEG library - version 1.02

Copyright (C) 1999-2006, MIYASAKA Masaru.

This software is provided 'as-is', without any express or implied
warranty.  In no event will the authors be held liable for any damages
arising from the use of this software.

Permission is granted to anyone to use this software for any purpose,
including commercial applications, and to alter it and redistribute it
freely, subject to the following restrictions:

1. The origin of this software must not be misrepresented; you must not
   claim that you wrote the original software. If you use this software
   in a product, an acknowledgment in the product documentation would be
   appreciated but is not required.
2. Altered source versions must be plainly marked as such, and must not be
   misrepresented as being the original software.
3. This notice may not be removed or altered from any source distribution.
