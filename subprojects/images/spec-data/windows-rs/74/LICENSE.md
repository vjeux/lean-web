# Copyright and license of what is taken from windows-rs

Microsoft's pages on bitmaps and icons leave the types of the members of their structures and the numbers of their named values to the header `wingdi.h`. `Images.Gen.Bmp.Structures` has them from [windows-rs](https://github.com/microsoft/windows-rs) 74, whose `metadata/win32/wingdi.rdl` was made from that header: `cargo xtask gen` reads it, and writes the module.

The changes: names, types and numbers stand as the Lean of this repository has them, and only those that the pages speak of.

They are under the notice and license below, and not under the MIT license of the rest of the repository.

It can be had under the MIT license or under the Apache license 2.0; here it is the first one.

MIT License

Copyright (c) Microsoft Corporation.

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
SOFTWARE
