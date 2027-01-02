# web-platform-tests in the pages of the semantics

The suite `wpt` (spec 004 FR2) opens the pages of [web-platform-tests](https://web-platform-tests.org) in the Lean program `lean-web-wpt`, with the `testharness.js` that the suite ships, and gives a verdict for each subtest.

```sh
cargo xtask conformance wpt                                    # every slice that the expectations name
cargo xtask conformance wpt dom/events/Event-constants.html    # one page, or a directory
cargo xtask conformance wpt --last                             # the last run's results, without a run
```

## Add a directory

```sh
cargo xtask conformance wpt dom/events --update
```

runs `dom/events` and writes what does not pass into `tests/expectations/wpt/latest.txt`, with a line `run dom/events`. From then on each cycle runs it, and something that goes wrong in another way, or passes now, is told. When the whole of a directory of `tests/expectations/wpt/skip.toml` runs, its line there goes.

What does not pass stands under what it says:

- `skip: unsupported: <name>`: the work of the subtest came to a step that nobody has written yet, by the name of the operation, or of the member that a script has asked for: `get LinkStyle.sheet`. The others of the page go on as if nobody had begun that work.
- `fail: <message>`: a wrong answer, with the harness's message, or the class of an error that has none. This is what somebody has to look at.
- `timeout: limit: steps`: 150 million steps are not enough for the page, or 450 million with `timeout=long`. The harness alone takes 34 million.
- The page has a line of its own, without ` | <subtest>`, when something outside of its subtests stopped, or when the harness says so itself.

## See one page

```sh
cargo build --release -p wpt-tests
target/release/wpt-tests page .lake/build/bin/lean-web-wpt dom/events/Event-constants.html <directory of the input wpt> <directory of the input wpt-css>
```

prints what the page asks the network for and when, what the harness says of each subtest, what stopped, and how many steps it took.

## What is here

| File | What it is |
|---|---|
| `report.js` | Stands in the place of `resources/testharnessreport.js`, which the suite leaves to whoever runs it: it tells of each subtest that it begins and what came of it |
| `testdriver-vendor.js` | Stands in the place of `resources/testdriver-vendor.js`: clicks, keys and what else a user does. None of it is there yet, and what asks for it stops by its name |
| `own/` | Pages about the harness itself, each with what has to come of it in the file beside it |

**A step that is not written** ends the work that came to it, and not the page. The state of a run is a value, so the program keeps where each step of a subtest, each script, listener, task and microtask began; when the run stops, it goes back to there, and the page hears in place of that work why it stopped (`lean/Run/Harness.lean`). Whose work it was follows from its causes: a timer that a subtest has set is work of that subtest.

**The network** is a model of the suite's own server (`crates/wpt-tests/src/server.rs`): files with the types and the headers that WPT's server gives them, `.headers`, `.sub.` and `?pipe=`, the documents that it makes for `.any.js`, `.window.js` and `.worker.js`, and the hosts and ports of its default configuration. What a program in Python would answer, it has not: such a request stops by the program's name.

**What does not run** is on the list, with its reason: reference tests, which compare drawings, those that ask for a person, and those in workers, as long as nobody has written these.

## Hold it against WPT's own tools

Which files are tests, of which kind and with which addresses, is read here by the rules of `tools/manifest/sourcefile.py`. In a checkout of web-platform-tests at the pinned commit, `./wpt manifest` writes its own list, and

```sh
target/release/wpt-tests manifest <that list as lines> <directory of the input wpt> <directory of the input wpt-css>
```

says what is different. On Jan 2 2027 nothing was, in 55,404 tests.

And with `./wpt serve` running there,

```sh
target/release/wpt-tests server 127.0.0.1:8000 <the checkout> dom
```

asks it and the model for every file of a directory, and for every document that is made for one. On the same day 92,057 of 92,660 answers were the same in status, headers and bytes, for the directories of both inputs; 598 are those of programs in Python and of files that say a whole response, and 5 were different, for that server ran without HTTP/2 and WebTransport.
