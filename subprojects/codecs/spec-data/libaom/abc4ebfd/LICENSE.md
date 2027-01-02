# Copyright and license of what follows libaom in `subprojects/codecs`

One number in `lean/Codecs/Av1/Decode.lean` is a choice of [libaom](https://aomedia.googlesource.com/aom), commit `abc4ebfd768677eae3d34ba08c47538037ed1d36`: `Rules.libraries` leaves a frame with superresolution at least 16 samples wide, or as wide as it is shown when that is less (`calculate_scaled_size_helper` in `av1/common/resize.c`). AV1's specification has no such width ([the page about it](../../../../../docs/spec-issues/av1-narrow-frames.md)).

The file was read on Jan 2 2027 in a copy that says it is of this commit; the address itself could not be opened then. libaom 3.15.3, which was run on Dec 30 2026, does the same.

The change: the number is written in Lean. No file of libaom is in this repository.

## Copyright notice of this file

Copyright (c) 2016, Alliance for Open Media. All rights reserved.

Its header names the license below and a [patent license](https://www.aomedia.org/license/patent), version 1.0, of the same alliance.

## The license

Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the following conditions
are met:

1. Redistributions of source code must retain the above copyright
   notice, this list of conditions and the following disclaimer.

2. Redistributions in binary form must reproduce the above copyright
   notice, this list of conditions and the following disclaimer in
   the documentation and/or other materials provided with the
   distribution.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
"AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS
FOR A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE
COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT,
INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING,
BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES;
LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER
CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT
LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN
ANY WAY OUT OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE
POSSIBILITY OF SUCH DAMAGE.
