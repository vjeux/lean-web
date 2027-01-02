# NodeHost

What runs Node: V8, Linux and the libraries for Node's own C++ ([`NodeProgram`](../NodeProgram/README.md)), on the machine that runs JavaScript, and the program `lean-web-node`. Spec [021](../../specs/021-node/spec.md) FR26, and its DEC-14 on how the two run together.

Node's C++ calls V8 by its API, `v8::Object::Get`. Here each such function is an algorithm in the notation that ECMA-262 is written in (`spec-data/node-source/26.15.1/v8-*.notation`), and it calls those of ECMA-262. So C++ and JavaScript see the same objects, and what is proved of `Get` holds for both. What a call of C++ gives to an algorithm, and what it gets back, the declaration in V8's headers says: a program writes that piece (`crates/node-host`).

Nothing builds it by itself, for it needs all of `NodeProgram`, which is large. `lake build NodeHost` makes it, and `lake build lean-web-node` the program.

**How far it is.** `cargo xtask conformance node` runs seventeen small programs of ours, `tests/node/programs/`, here and in the pinned Node. Fourteen write the same bytes and end with the same code: files, whole directories that are copied and removed, paths, buffers, URLs, events, timers, every digest that the release has a name for, `util.inspect`, values that go to another thread or into bytes, modules of both kinds with their `package.json`, `process.exit`. `faults` has files `package.json` that are no JSON texts and that Node takes all the same ([why they are refused here](../../DIFFERENCES.md)). `errors` does not: an error that the language itself throws has an empty message here, and `stack` of every error is `undefined`. Neither does `prototypes`, about how `util.inspect` names some objects. The fourteen stay away from all that, so they say nothing of it. Of **Node's own tests** 195 were tried, and 113 end with 0 as in the release, and 10 more that skip themselves there too ([plan](../../specs/021-node/plan.md)). What a function of somebody else would do that nobody has written yet stops with its name, and `to-write.txt` has every such place: of OpenSSL there are digests, errors, names, memory and BIO so far, and the rest of it, c-ares, zlib, Brotli, Zstandard, SQLite, uvwasi, llhttp and most of nghttp2 are to come. `cargo xtask callers --apart` finds them in what Lean's kernel has checked, so the list can not be forgotten.

| Module | Has |
|---|---|
| `World.lean` | what is around C++'s memory: the machine's store, the values that C++ has handles of, and the questions that it has asked |
| `Files.lean` | files, pipes and clocks as the system has them, for that world |
| `Call.lean` | how C++ calls an algorithm: it runs at once, or it becomes a question |
| `Shape.lean` | what each type of V8's declarations is for an algorithm, and what comes back |
| `Memory.lean` | the operations by which an algorithm reads and writes memory of C++ |
| `Hand/V8.lean` | the functions of V8's headers that work on C++'s memory themselves: handles, the frame of a call, `cppgc` |
| `Program.lean` | ES2026, the standards of the web that Node's C++ asks for, and V8, as one program |
| `Gen/V8….lean`, `Gen/Ada.lean` | V8's algorithms and ada's, and `v8`, all of them |
| `Gen/Pieces.lean` | `v8Api`, which answers every function of V8 that the program calls |
| `C.lean`, `System.lean` | C's library and the calls of Linux, by the pages of the Linux manual, and what of them has to wait or to ask |
| `Others.lean`, `Base64.lean`, `Ada.lean`, `Json.lean` | every other library that Node's C++ calls, one value for each: simdutf, ada, simdjson, ICU, OpenSSL |
| `Openssl/` | OpenSSL between Node's C++ and our `Crypto`, by its manual: its objects and errors, its names, digests and streams of bytes (BIO) |
| `Gen/OpensslNames.lean`, `Gen/OpensslErrors.lean`, `Gen/Errors.lean` | OpenSSL's names, numbers and texts from its own files, and the texts that glibc has for the errors of the system |
| `Asked.lean` | what others call back in Node's C++ by a pointer |
| `Printed.lean`, `Calls/` | files of calls in C++ that print the same lines as addons in the release and as Lean here (spec 021 DEC-15) |
| `Filesystem.lean`, `Stack.lean` | what `std::filesystem` asks the system, by the C++ draft; and OpenSSL's stacks of pointers |
| `Gen/Stops.lean` | for each of these a structure of what is there, and stops for the rest |
| `to-write.txt`, `stopping.txt` | every function of others that stops with a name for some of what it can be given, with the words of each stop, and the functions of Node's C++ that come to one |
| `Release.lean` | what differs between releases of Node and is not in their sources |
| `Environment.lean`, `Into.lean` | the two sides as one environment of the machine: how JavaScript calls C++, and how C++ goes on after an answer |
| `Process.lean`, `Main.lean` | a process with its threads, its files and its clock, and the program; for a suite it keeps Node's start, and the next script goes on from there |
| `Gen/Traced.lean` | the same calls, each noted by its name, for who looks where a run stops |
| `Base64Test.lean` | base64 beside the algorithm of the Infra Standard |
| `FilesystemTest.lean` | `std::filesystem` beside a program that the system's compiler makes: 54 calls, each with what it gives and the number of its error |
| `ApiTest.lean` | calls of V8 from C++, held to what an addon with the same calls prints in the pinned Node |
