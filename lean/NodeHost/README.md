# NodeHost

What runs Node: V8 for Node's own C++ ([`NodeProgram`](../NodeProgram/README.md)), on the machine that runs JavaScript. Spec [021](../../specs/021-node/spec.md) FR26, and its DEC-14 on how the two run together.

Node's C++ calls V8 by its API, `v8::Object::Get`. Here each such function is an algorithm in the notation that ECMA-262 is written in (`spec-data/node-source/26.15.1/v8-*.notation`), and it calls those of ECMA-262. So C++ and JavaScript see the same objects, and what is proved of `Get` holds for both. What a call of C++ gives to an algorithm, and what it gets back, the declaration in V8's headers says: a program writes that piece (`crates/node-host`).

Nothing builds it by itself, for it needs all of `NodeProgram`, which is large. `lake build NodeHost` makes it.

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
| `Gen/to-write.txt` | which of these stop with their names, for nobody has written them yet |
| `ApiTest.lean` | calls of V8 from C++, held to what an addon with the same calls prints in the pinned Node |
