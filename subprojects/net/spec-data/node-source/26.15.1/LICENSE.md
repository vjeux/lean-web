# Copyright and license of what follows Node, llhttp, nghttp2 and c-ares in `subprojects/net`

`Net` does what the RFCs say. Beside that it can do what the pinned Node does otherwise, for the comparison with it and for programs that want it, and says so field by field. Parts of this follow source files of [Node](https://github.com/nodejs/node/tree/v26.15.1) 26.15.1 and of three libraries that it brings along: llhttp 9.5.0, nghttp2 1.71.0 and c-ares 1.34.9. `external.toml` pins them as `node-source`, and Node's JavaScript as `node`.

The changes: what follows these files is written anew in Lean and Rust, with names and words of its own. No source file of these programs is in this repository.

## Which parts follow which files

No commit says which file a field comes from. They were found by comparing with the running program (`cargo xtask differential net/http1`, `net/messages` and `net/http2`) and by reading these files, so each can come from the one, from the other or from both. What was read is known from the record of the commands that were run then. Each field names its program in its comment.

| Part of `subprojects/net/` | Files that were read for it |
|---|---|
| The fields of `Leeway` and `Departures` in `lean/Net/Http/Departures.lean` and of `Serving` and `Served` in `lean/Net/Http/Http1Messages.lean` that name llhttp, with `isAnyTarget` | llhttp: `deps/llhttp/src/llhttp.c`, `deps/llhttp/src/http.c` |
| The methods in `lean/Net/Profile/Node.lean`, those of RTSP and ICE too | llhttp: `deps/llhttp/include/llhttp.h` |
| The fields in the same two modules that name Node, such as `mostHead`, `mostExtensions`, `mostFields`, `forgetsVersion` and `alwaysTunnels` | Node: `src/node_http_parser.cc`, `src/node_options.cc`, and its JavaScript: `lib/internal/http/agent.js`, `client.js`, `common.js`, `incoming.js`, `outgoing.js`, `server.js` |
| The fields of `Leeway` and `Departures` in `lean/Net/Http/Http2Departures.lean` that name nghttp2 | nghttp2: `deps/nghttp2/lib/nghttp2_session.c`, `nghttp2_http.c`, `nghttp2_frame.c` |
| The numbers in `choices` and `leeway2` of `lean/Net/Profile/Node.lean`: 200 promises, 65,536 bytes in a string, 8 `CONTINUATION` frames, 32 settings | nghttp2: `deps/nghttp2/lib/nghttp2_hd.h`, `nghttp2_session.c`, `includes/nghttp2/nghttp2.h`. Nothing records where the 200 was found; `nghttp2_session.h` has it |
| The fields in `Http2Departures.lean` that name Node, such as `endsForLength`, `endsForPongs`, `takesEmptyData` and `endsForAltSvc` | Node: `src/node_http2.cc`, `src/node_http2.h`, and its JavaScript: `lib/internal/http2/core.js`, `util.js` |
| The errors of nghttp2 by their numbers, in `crates/net-tests/src/http2/mod.rs` | nghttp2: `deps/nghttp2/lib/includes/nghttp2/nghttp2.h` |
| `special` in `lean/Net/Dns/Name.lean`: the eight characters that get a back-slash in a name | c-ares: `deps/cares/src/lib/record/ares_dns_name.c` |

Read, and followed by nothing here: `deps/nghttp2/lib/nghttp2_hd.c` and `nghttp2_submit.c`, when `Net.Hpack.Encoder` was written, which goes by RFC 7541; `src/cares_wrap.cc`, `lib/internal/dns/utils.js` and Node's JavaScript for TLS (`lib/internal/tls/`), for what Node asks of a library; and `deps/undici/undici.js`, for whether it has a cache.

## Copyright notices of these files

Copyright Joyent, Inc. and other Node contributors.: `node_http_parser.cc`, and those of Node's JavaScript above but for HTTP/2's. `node_http2.cc`, `node_http2.h` and HTTP/2's JavaScript name nobody, so the notice of Node as a whole stands for them.

Copyright (c) 2012 Tatsuhiro Tsujikawa: `nghttp2_session.c`, `nghttp2_session.h`. Copyright (c) 2013 Tatsuhiro Tsujikawa: `nghttp2_frame.c`, `nghttp2_hd.h`. Copyright (c) 2013, 2014 Tatsuhiro Tsujikawa: `nghttp2.h`. Copyright (c) 2015 Tatsuhiro Tsujikawa: `nghttp2_http.c`.

Copyright (c) 2023 Brad House: `ares_dns_name.c`.

The files of llhttp name nobody, so the notice of llhttp as a whole stands for them.

## Node

```
Node.js is licensed for use as follows:

"""
Copyright Node.js contributors. All rights reserved.

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to
deal in the Software without restriction, including without limitation the
rights to use, copy, modify, merge, publish, distribute, sublicense, and/or
sell copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in
all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING
FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS
IN THE SOFTWARE.
"""

This license applies to parts of Node.js originating from the
https://github.com/joyent/node repository:

"""
Copyright Joyent, Inc. and other Node contributors. All rights reserved.
Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to
deal in the Software without restriction, including without limitation the
rights to use, copy, modify, merge, publish, distribute, sublicense, and/or
sell copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in
all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING
FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS
IN THE SOFTWARE.
"""
```

## llhttp

```
This software is licensed under the MIT License.

Copyright Fedor Indutny, 2018.

Permission is hereby granted, free of charge, to any person obtaining a
copy of this software and associated documentation files (the
"Software"), to deal in the Software without restriction, including
without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to permit
persons to whom the Software is furnished to do so, subject to the
following conditions:

The above copyright notice and this permission notice shall be included
in all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS
OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF
MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN
NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR
OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE
USE OR OTHER DEALINGS IN THE SOFTWARE.
```

## nghttp2

```
The MIT License

Copyright (c) 2012, 2014, 2015, 2016 Tatsuhiro Tsujikawa
Copyright (c) 2012, 2014, 2015, 2016 nghttp2 contributors

Permission is hereby granted, free of charge, to any person obtaining
a copy of this software and associated documentation files (the
"Software"), to deal in the Software without restriction, including
without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to
permit persons to whom the Software is furnished to do so, subject to
the following conditions:

The above copyright notice and this permission notice shall be
included in all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND,
EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF
MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE
LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION
OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION
WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
```

## c-ares

```
MIT License

Copyright (c) 1998 Massachusetts Institute of Technology
Copyright (c) 2007 - 2023 Daniel Stenberg with many contributors, see AUTHORS
file.

Permission is hereby granted, free of charge, to any person obtaining a copy of
this software and associated documentation files (the "Software"), to deal in
the Software without restriction, including without limitation the rights to
use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of
the Software, and to permit persons to whom the Software is furnished to do so,
subject to the following conditions:

The above copyright notice and this permission notice (including the next
paragraph) shall be included in all copies or substantial portions of the
Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```
