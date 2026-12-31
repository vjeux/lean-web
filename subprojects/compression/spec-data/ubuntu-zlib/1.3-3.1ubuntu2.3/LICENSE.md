# Copyright and license of what is taken from zlib 1.3

These modules are ported from [zlib](https://zlib.net) 1.3 as Ubuntu has it, 1.3-3.1ubuntu2.3, whose sources `external.toml` pins as `ubuntu-zlib`, and from Chromium's copy, which does the same in most of them:

- `Compression.Encoders.Zlib.Trees` and `Compression.Encoders.Zlib.Tables`, from `trees.c` and `trees.h`;
- `Compression.Encoders.Zlib.Deflate` and `Compression.Encoders.Zlib.Stream`, from `deflate.c` and `deflate.h`;
- `Compression.Encoders.WebKit.config`, from the table in `deflate.c`.

They are altered: written in Lean, without what no browser asks for, with whole numbers in the place of the hardware's and with functions that give a new state in the place of memory that changes. What else is
otherwise than there stands at the top of each module.

They are under the notice and license below, and not under the MIT license of the rest of the repository.

Copyright (C) 1995-2023 Jean-loup Gailly and Mark Adler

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

Jean-loup Gailly        Mark Adler
jloup@gzip.org          madler@alumni.caltech.edu
