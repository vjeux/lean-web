# NodeProgram

Node's own C++ as one program: every function of `src/`, libuv, HdrHistogram, ncrypto, merve and nbytes that a program of Node reaches from `node::Start`, as a Lean function under its name, with its file and line. Spec [021](../../specs/021-node/spec.md) FR25; `crates/node-program` writes it, `cargo xtask gen node-program`.

[`NodeHost`](../NodeHost/README.md) runs it, as `lean-web-node`; the [README of `Node`](../Node/README.md) says how to use that. No build of everything has it, for it is as much to build as all that it rests on: `lake build NodeProgram`.

| Module | Has |
|---|---|
| `Gen/Numbers.lean` | the size of each class, the place of each field, and the numbers of its enumerations |
| `Gen/Others.lean` | `Outside`, what the program calls and somebody else answers, by whose it is: V8, OpenSSL, the library of C with the calls of Linux, and the others; `refused.…`, which only stop, `unsupported` with their names (FR21); `nobody.…`, which nothing calls; and `Through`, the calls that an object or a pointer decides |
| `Gen/Variables.lean` | `variables`, the memory that the program begins with |
| `Gen/Src….lean`, `Gen/Deps….lean`, `Gen/Library….lean` | the functions, by the file of the C++ that has them |
| `Gen/All.lean` | `through`, which says what each of the decided calls leads to, and `begin_`, what is done before `main` |
| `Gen/places.txt` | the functions of Node that are here, for each file by their lines |
| `Gen/uncalled.txt` | those of them that nothing in the program comes to: they are for what isn't there yet, such as the answers of c-ares |
| `Gen/to-write.txt` | what the program calls of C++'s own library and nobody has written yet |
| `Gen/made-from.txt` | a number for what all of it was made from, and one for what was made |

A function gives its value in the monad `Node.Cpp.M`, which has the memory: bytes, of which some may be written by nobody. What C++ leaves undefined stops as `undefined`, with the reason, and seven functions of C++'s own library stop as `missing`, for nobody has written what they need (`STOPS` in `crates/node-program/src/main.rs`).
