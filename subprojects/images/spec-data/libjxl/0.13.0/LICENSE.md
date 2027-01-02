# Copyright and license of what is taken from libjxl

At the places where ISO/IEC 18181 leaves a decoder without an answer, or where its own suite does otherwise, these parts of the repository do what [libjxl](https://github.com/libjxl/libjxl) does, by its source in version 0.13.0 and, for the first one, 0.8.2:

- `share` in `JpegXl.Jpeg`, from `lib/jxl/dec_group.cc` and `lib/jxl/chroma_from_luma.h`;
- `sums` in the same module, from `lib/jxl/jpeg/jpeg_data.cc`, and how the scans of a packed JPEG file are written where [the page on JPEG XL's slips](../../../../../docs/spec-issues/jpeg-xl-slips.md) says so, from `lib/jxl/jpeg/dec_jpeg_data_writer.cc`;
- what `JpegXl.Modular`, `JpegXl.Decode`, `JpegXl.Feature`, `JpegXl.Matrix` and `JpegXl.VarDct` do with `isBrowser`, from `lib/jxl/dec_group.cc`, `lib/jxl/dec_modular.cc`, `lib/jxl/dec_patch_dictionary.cc`, `lib/jxl/quant_weights.cc` and `lib/jxl/modular/transform/palette.h`, which do there what [jxl-rs](../../jxl-rs/0.8.0/LICENSE.md) does.

All else of `JpegXl` is from the text. The changes: they are written in Lean, and are a line or a few lines each.

They are under the notice and license below, and not under the MIT license of the rest of the repository.

Copyright (c) the JPEG XL Project Authors.
All rights reserved.

Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the following conditions are met:

1. Redistributions of source code must retain the above copyright notice, this
   list of conditions and the following disclaimer.

2. Redistributions in binary form must reproduce the above copyright notice,
   this list of conditions and the following disclaimer in the documentation
   and/or other materials provided with the distribution.

3. Neither the name of the copyright holder nor the names of its
   contributors may be used to endorse or promote products derived from
   this software without specific prior written permission.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE
DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE
FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL
DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR
SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER
CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY,
OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.

## Patents

Additional IP Rights Grant (Patents)

"This implementation" means the copyrightable works distributed by
Google as part of the JPEG XL project.

Google hereby grants to You a perpetual, worldwide, non-exclusive,
no-charge, royalty-free, irrevocable (except as stated in this section)
patent license to make, have made, use, offer to sell, sell, import,
transfer and otherwise run, modify and propagate the contents of this
implementation of JPEG XL, where such license applies only to those patent
claims, both currently owned or controlled by Google and acquired in
the future, licensable by Google that are necessarily infringed by this
implementation of JPEG XL.  This grant does not include claims that would be
infringed only as a consequence of further modification of this
implementation.  If you or your agent or exclusive licensee institute or
order or agree to the institution of patent litigation against any
entity (including a cross-claim or counterclaim in a lawsuit) alleging
that this implementation of JPEG XL or any code incorporated within this
implementation of JPEG XL constitutes direct or contributory patent
infringement, or inducement of patent infringement, then any patent
rights granted to you under this License for this implementation of JPEG XL
shall terminate as of the date such litigation is filed.
