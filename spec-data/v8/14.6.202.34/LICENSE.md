# Copyright and license of what is taken from V8

These parts of the repository are ported from [V8](https://github.com/v8/v8) 14.6.202.34, the version in the Node release that
`external.toml` pins:

- `lean/EcmaEngine/V8/Fdlibm.lean`, from `src/base/ieee754.cc`, which V8 adapted from fdlibm;
- `lean/EcmaEngine/V8/Dates.lean`, from `src/date/dateparser.h`, `src/date/dateparser-inl.h` and `src/date/dateparser.cc`;
- `lean/EcmaEngine/V8/Power.lean`, from `src/numbers/ieee754.cc`;
- the five codes of `currenciesOfV8` in `lean/Intl/Answers/Services.lean`, from `src/objects/intl-objects.cc`;
- three names of Greenwich in `takenForUtc` of `lean/Intl/Zones/Formatter.lean`, from `src/objects/js-date-time-format.cc`;
- the operations of "How V8 sorts" in `spec-data/ecma262/es2026/phrasebook.txt`, from `third_party/v8/builtins/array-sort.tq`, which
  V8 ported from Python's `Objects/listobject.c`, and `SortHalves` among them from `src/builtins/typed-array-sort.tq`. The modules
  that are generated from the phrasebook have them too.

The changes to the first three: they are written in Lean, with exact arithmetic in the place of the hardware's. Those to the sort
are under "Python" below.

They are under the notices and licenses below, and not under the MIT license of the rest of the repository.

## V8

Copyright 2014, the V8 project authors. All rights reserved.

Redistribution and use in source and binary forms, with or without modification, are permitted provided that the following
conditions are met:

- Redistributions of source code must retain the above copyright notice, this list of conditions and the following disclaimer.
- Redistributions in binary form must reproduce the above copyright notice, this list of conditions and the following disclaimer in
  the documentation and/or other materials provided with the distribution.
- Neither the name of Google Inc. nor the names of its contributors may be used to endorse or promote products derived from this
  software without specific prior written permission.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT
NOT LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE
COPYRIGHT OWNER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES
(INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS
INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR
OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.

## fdlibm

Copyright (C) 1993-2004 by Sun Microsystems, Inc. All rights reserved.

Developed at SunSoft, a Sun Microsystems, Inc. business. Permission to use, copy, modify, and distribute this software is freely
granted, provided that this notice is preserved.

## Python

Copyright (c) 2001, 2002, 2003, 2004, 2005, 2006, 2007, 2008, 2009, 2010, 2011, 2012, 2013, 2014, 2015, 2016, 2017, 2018 Python
Software Foundation; All Rights Reserved

The license is in [LICENSE.python](LICENSE.python), as V8 has it in `third_party/v8/builtins/LICENSE`. It asks for a brief summary
of the changes:

- The sort is written again as steps in this project's notation of the standard, after reading V8's port of it to Torque. No code
  is copied.
- It calls the comparator with the same values in the same order as V8 does. That is what a program can see of it, and the reason
  for having it.
- Lists of the notation take the place of the arrays, of the stack of runs and of the temporary array: a run is found, merged and
  put back as a List of its own.
- What V8 has for each kind of elements, and what only serves speed, is left out.
