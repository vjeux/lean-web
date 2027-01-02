# Plan: Node (spec 021)

Node's own JavaScript runs as it is, so the work is what it gets from C++: 1,505 members of its bindings (spec 021 FR1), 1,402 without what is refused (DEC-7), and behind them the functions at 8,802 places that a program can come to (DEC-8). A member is its function in C++, and each function becomes Lean from clang's tree of it (FR25), a library or a part of `src/` at a time, whole files and never the one function that is needed next.

## Files

| File | Holds |
|---|---|
| `crates/node-source/` | the reader of Node's C++ (FR24): `token.rs` and `preprocess.rs` the text, `parse.rs` and `ast.rs` its grammar, `source.rs` what the files declare, `types.rs` what a name means, `bindings.rs` what each binding has, `js.rs` what `lib/` asks for, `lean.rs` the generated modules, `units.rs` the units, `functions.rs` which functions a program reaches |
| `crates/node-source/src/tree/` | C and C++ as Lean functions (FR25): `json.rs` clang's tree, `program.rs` what a name in it means, `expr.rs`, `object.rs` and `body.rs` what an expression, an object and a statement become, `pieces.rs` loops and long branches as functions of their own, `lower.rs` the classes with their sizes and places, `lean.rs` the modules; `calls.rs`, `runtime.rs` and `search.rs` the comparison with the compiled library |
| `crates/node-source/src/tree/linked.rs`, `crates/node-program/` | the files of `src/`, libuv, HdrHistogram, ncrypto, merve and nbytes as one program, joined as a linker does it: what has a name for the linker is there once, what one file has for itself stays its own, and what none has comes from outside, by whose it is |
| `lean/NodeProgram/Gen/` | that program, a module for some functions of each file; only what runs Node builds it (spec 003 FR17) |
| `spec-data/node-source/26.15.1/v8-*.notation`, `crates/node-host/`, `lean/NodeHost/` | V8 for that program (FR26): its API as algorithms, the pieces between these and the functions that C++ calls, and the world around C++'s memory, where a call is done at once or asked (DEC-14) |
| `lean/Node/Cpp/` | what that Lean stands on: `Memory.lean` the bytes, `Number.lean` the numbers of C on x86-64, `Library.lean` what C's library does, `Calls.lean` the calls of the comparison |
| `lean/Node/Gen/` | what it writes: a module for each binding, and `Program.lean`, the program of the notation that they are together; a folder for each library, with a module for each file of its C |
| `lean/Node/Binding.lean` | how a function of C++ is declared, and what a class of it is |
| `lean/Node/LinkTest.lean` | the bindings beside ECMA-262 |

What stops with its name is in `lean/NodeHost/to-write.txt`, of V8's API, of every other library and of C++ itself, and the functions of Node that come to it are in `stopping.txt` beside it. `cargo xtask callers --apart --write` finds both in what Lean's kernel has checked, so nobody keeps them by hand.

## How far programs come

On Jan 1 2027, by `lean-web-node`:

- **Programs of ours** (`cargo xtask conformance node`): fourteen do what the pinned Node does, byte for byte, and none of them prints the message of an error that the language throws, or a stack. Four do not: `globals`, which loads every module and stops where the root certificates are read; `errors`, for such a message is empty here and `stack` is `undefined`; `prototypes`, for `util.inspect` names the class of an object whose prototype has no prototype otherwise; and `faults`, whose files `package.json` are no JSON texts and are refused here on purpose (`DIFFERENCES.md`).
- **Node's own tests**, tried by hand and in no suite yet, as Node's runner starts them and with nothing switched off: none of 195 files ends with exit code 0. `test/common` looks at every global and so loads `node:tls`, which starts a thread that reads the root certificates, and that stops at `PEM_read_bio_X509`, which is not written. Until January 2 this place said that 113 end with 0 and 10 more skip themselves. That was the run of a program with a reader for certificates that was taken out before the commit, and nothing on `main` has had it. The release, run in the same way, ends 194 of them with 0. They are every ninth file of `test/parallel` in the order of their names, without those whose names begin with the network, cryptography, child processes, workers, streams, compression and some others, so this is no share of all of Node's tests.
- **A start** takes near a minute, and nine tenths of the steps of a small script are the same whatever it does. So the runner of a suite keeps the state before the path of the script is asked for, and the next script goes on from there, in some 6 s (`Host.Reaches.trans` says why it is the same run). It holds for scripts with the same options, environment and directory.

What stopped the other 72 in that run: a child process 29 (`socketpair`, `fork`), an error 13, whose empty message hides why, or a test that asks for a message or a stack, `log` of C's library 5, an option of V8 that is not known here 4, a watch on a directory 4, `sendfile` 3, a report at a start with its options 3, TLS 2, and for the other 9 as many causes.

## The C and C++, in this order

| Step | Files | Places that a program reaches |
|---|---|---|
| 1. HdrHistogram | 1 | 66 |
| 2. `src/`, and the headers of V8 and Abseil that it uses | 150 | 7,309 |
| 3. merve and nbytes | 2 | 94 |
| 4. libuv | 35 | 578 |
| 5. ncrypto, Node's own code around OpenSSL (DEC-12) | 2 | 755 |

All of these are in the program. What a function gets from elsewhere is a parameter of it (`Outside`), so a library stands by itself before Linux, V8 or another library is there. What is written by hand then fills these in: V8's API over ECMA-262, the calls of Linux over the kernel of `lean/Host`, the libraries of C and C++ that have no source here, and between Node and what a standard describes (DEC-12) a module for each library that Node calls for it: llhttp and nghttp2 in front of `Net`, OpenSSL in front of `Net` and `Crypto`, c-ares in front of the DNS of `Net`, ada and simdutf in front of `Web`, simdjson in front of ECMA-262's JSON, zlib, Brotli and Zstandard in front of `Compression`, and uvwasi in front of WASI, which is written from the text of its preview 1.

## The members of the bindings, in this order

| Step | Units | What works after it |
|---|---|---|
| 1. The list, with every function declared | 67 lists of constants | nothing runs yet, and everything that is missing has a name |
| 2. The start: `internal/per_context/*`, `internal/bootstrap/{realm,node}`, the switches, `internal/main/run_main_module` | what these ask for of `util`, `errors`, `config`, `symbols`, `types`, `builtins`, `module_wrap`, `async_wrap`, `task_queue`, `timers`, `trace_events`, `process_methods`, `credentials`, `options`, `url`, `modules`, `contextify`, and `process` | `lean-web-run --host node script.js` with `require('path')` and `require('events')` |
| 3. What nearly every program uses: the rest of these, `buffer`, `string_decoder`, `encoding_binding`, `uv`, `os`, `constants` | about 330 | `util`, `assert`, `Buffer`, `url`, timers, promises, `console.log` |
| 4. Files: `fs`, `fs_dir`, `fs_event_wrap`, `permission`, `stream_wrap`, `pipe_wrap`, `tty_wrap` on the virtual file system | about 150 | `fs`, streams of files, ES modules from files |
| 5. The network and processes: `tcp_wrap`, `udp_wrap`, `cares_wrap`, `http_parser`, `process_wrap`, `spawn_sync`, `signal_wrap`, `js_stream`, `stream_pipe`, `messaging`, `worker`, `locks`, `blob`, `block_list` | about 190 | `net`, `http`, `child_process`, workers |
| 6. What has a library of its own: `crypto`, `tls_wrap`, `http2`, `zlib`, `icu`, `wasi`, `wasm_web_api`, `url_pattern` | about 440 | `crypto`, `https`, `zlib`, WASI |
| 7. The rest: `performance`, `v8`, `heap_utils`, `watchdog`, `webstorage`, `serdes`, `ipc_serdes`, `diagnostics_channel`, `cjs_lexer`, `sqlite` once spec 060 DEC-6 has it | about 230 | every built-in module |

Node's own tests (`test/parallel` and the others of FR11) measure each step from the second one on.

## Speed

Reading all of `lib/` takes minutes and starting takes most of a minute, before the first line of a program (spec 021 DEC-6), so a run begins from a start that is kept: made when the project is built, by the same machine and the same parser, in a file whose name has the hash of all that it is made from, and made again and compared in the cycle.
