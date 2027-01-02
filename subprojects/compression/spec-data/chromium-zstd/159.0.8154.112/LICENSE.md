# Copyright and license of what is taken from Zstandard's decoder

These modules are ported from the decoder of [Zstandard](https://github.com/facebook/zstd) as Chromium has it in 159.0.8154.112, whose sources `external.toml` pins as
`chromium-zstd`, and as Firefox 162.0.2 has it (`firefox-compression`), which does the same in these functions:

- `Compression.Zstd.Loose`, from `lib/common/bitstream.h` and `lib/decompress/huf_decompress.c`;
- `Compression.Zstd.Wrapped`, from `FSE_readNCount_body` in `lib/common/entropy_common.c`;
- `Compression.Zstd.History`, `Context.inBuffer` and `copyOver` in `Compression.Zstd.Sequences`, from `ZSTD_decompressStream` in `lib/decompress/zstd_decompress.c`, and `ZSTD_checkContinuity` and `ZSTD_execSequence` in
  `lib/decompress/zstd_decompress_block.c`.

They are altered: written in Lean, with whole numbers in the place of the hardware's and with functions that give a new state in the place of memory that changes. What else is otherwise than there stands at the top of
each module.

They are under the notice and license below, and not under the MIT license of the rest of the repository.

## Zstandard

BSD License

For Zstandard software

Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved.

Redistribution and use in source and binary forms, with or without modification,
are permitted provided that the following conditions are met:

 * Redistributions of source code must retain the above copyright notice, this
   list of conditions and the following disclaimer.

 * Redistributions in binary form must reproduce the above copyright notice,
   this list of conditions and the following disclaimer in the documentation
   and/or other materials provided with the distribution.

 * Neither the name Facebook, nor Meta, nor the names of its contributors may
   be used to endorse or promote products derived from this software without
   specific prior written permission.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS" AND
ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE IMPLIED
WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE
DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE FOR
ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES
(INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES;
LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON
ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
(INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF THIS
SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
