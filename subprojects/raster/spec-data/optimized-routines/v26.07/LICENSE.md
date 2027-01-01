# Copyright and license of what is taken from Arm's Optimized Routines

`lean/Raster/Libm.lean` is ported from [Arm's Optimized Routines](https://github.com/ARM-software/optimized-routines) v26.07, but for its
arccosines: from `math/sinf.c`, `math/cosf.c`, `math/sincosf.h` and `math/sincosf_data.c`, from `math/powf.c`,
`math/powf_common.h`, `math/powf_log2_data.c` and `math/exp2f_data.c`, and from `math/log2f.c`, `math/log2f_data.c` and `math/exp2f.c`.
`lean/Raster/LibmWide.lean` is from `math/pow.c`, `math/pow_log_data.c` and `math/exp_data.c`. The changes: they are written in Lean, and one
function stands for the sine and the cosine.

The original is offered under the MIT license or the Apache License 2.0 with LLVM exceptions; it is used here under the first.

MIT License

Copyright (c) 1999-2022, Arm Limited.

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
