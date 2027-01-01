# Copyright and license of what is taken from WebKit

`Compression.Encoders.WebKit`, `Compression.Decoders.WebKit` and the namespace `Compression.Encoders.WebKit` of `Compression.Encoders.Given` are ported from [WebKit](https://github.com/WebKit/WebKit), whose files `external.toml` pins as `webkit-compression`: `CompressionStreamEncoder.cpp`,
`CompressionStreamEncoder.h` and `CompressionStream.js`; `DecompressionStreamDecoder.cpp`, `DecompressionStreamDecoder.h` and `DecompressionStream.js`; and `ZStream.cpp`. They are altered: written in Lean, without what is only there on
Apple's systems.

They are under the notice and license below, and not under the MIT license of the rest of the repository.

Copyright (C) 2022-2024 Apple Inc. All rights reserved.

Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the following conditions
are met:
1. Redistributions of source code must retain the above copyright
   notice, this list of conditions and the following disclaimer.
2. Redistributions in binary form must reproduce the above copyright
   notice, this list of conditions and the following disclaimer in the
   documentation and/or other materials provided with the distribution.

THIS SOFTWARE IS PROVIDED BY APPLE INC. ``AS IS'' AND ANY
EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR
PURPOSE ARE DISCLAIMED.  IN NO EVENT SHALL APPLE INC. OR
CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL,
EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT LIMITED TO,
PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY
OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
(INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
/
