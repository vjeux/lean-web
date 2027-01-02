# Building and checking

Everything goes through one command line, `cargo xtask` (spec 003 FR6). `cargo xtask --help` lists its commands; `cargo xtask <command> --help` says what one takes and which requirements it serves. Exit status: 0 passed, 1 found something wrong, 2 could not run.

## What a machine needs

- [rustup](https://rustup.rs) and [elan](https://github.com/leanprover/elan). They install the pinned Rust (`rust-toolchain.toml`) and Lean (`lean-toolchain`) the first time they are used. The Lean that builds what runs is [slean](https://github.com/vjeux/slean); stock Lean, which builds everything once more and judges the theorems, comes with `cargo xtask fetch`. On a machine that has stock Lean from elan and cannot reach GitHub, copy `~/.elan/toolchains/leanprover--lean4---v<version>` to `external/lean/<version>/release/lean-<version>-linux` (`cp -al` takes no room for it), and `cargo xtask fetch lean` takes it when it is the pinned one.
- `git`, `curl`, and `tar` with `xz` and `zstd`, to fetch the upstream inputs.
- A C compiler named `cc` that links, for Rust and for the programs that slean builds. Stock Lean brings its own.
- `libatomic.so.1`, for the Node that `differential node` compares with. Most systems have it with their C compiler.
- Libraries of a desktop, for the browser that `differential raster/chromium` compares with: its headless shell shows nothing, and is linked with them all the same. `ldd external/chromium/*/shell/*/chrome-headless-shell` names those that are missing. `deb.deps` beside it has the packages of Debian and Ubuntu. On Fedora and its relatives they are `nss`, `nss-util`, `nspr`, `atk`, `at-spi2-atk`, `at-spi2-core`, `dbus-libs`, `libX11`, `libXcomposite`, `libXdamage`, `libXext`, `libXfixes`, `libXrandr`, `libxcb`, `libxkbcommon`, `mesa-libgbm` and `alsa-lib`.

## From a clone to a green check

```
git clone https://github.com/vjeux/lean-web && cd lean-web
cargo xtask fetch
cargo xtask full-check --landing
```

`fetch` brings the inputs that some command reads into `external/`, each checked against its hash in `external.toml`: some 4 GB, for the checks compare with engines and suites. Whoever only builds needs none of them: `lake build Compression` works in a fresh clone, with nothing but elan, and so does a project that requires this one from git. Whoever changes a generator needs what that reads, which `cargo xtask fetch --to-build Compression` brings. A text that each person gets a copy of, for it is sold or handed out by a form, `fetch` can't bring, and says where one gets it; `cargo xtask fetch <input> --from <file>` takes it from your copy. Without it everything else is built and checked. `full-check --landing` runs what the change can affect: it compares with where the branch left `origin/main`, says what is different, and runs what `xtask/landing.toml` asks for then, or everything in it when nothing has changed. With 64 processors and 96 GB it runs its steps side by side, which share the processors, and otherwise one after the other; each is a command that you can run again by itself.

## While working

- `cargo xtask build [<target>]` has the generators write that you have changed, then builds the libraries and refuses warnings, `sorry` among them; `--allow-warnings` accepts them for now.
- `cargo xtask gen` only does the first of these. The generated Lean is in `Gen/` directories and is committed, so that nobody has to make it: commit what `gen` leaves together with the change of the generator or of its data. A generator that reads what it read at the commit where your branch left `origin/main` is not asked; `cargo xtask gen notation` or `cargo xtask gen Web` asks one all the same. When two branches have both changed what a generator writes, take either version of a file with a conflict and run `cargo xtask gen`: it writes all of it again.
- `cargo xtask spec-check` checks the specs, the names in their verification plans and every citation of them; `--coverage` says how each requirement's verification stands, `--citations` prints every citation with the title of what it cites, and `--whole-names` writes the names of a verification plan whole.
- `cargo xtask coverage` says how much of every subsystem is done, counted from the texts themselves, and which constructs hold the most back; `cargo xtask coverage Compression` shows the texts of one, and all that they wait for (spec 004 FR25). It needs the texts: `cargo xtask fetch` brings them.
- `cargo xtask test-knowledge` refuses a library module in which something of a test suite is: its name, a test's name, an input or an answer (spec 002 FR17). It compares with every suite that is fetched. What comes from somewhere else, an engine or a standard that is not fetched, gets a line in `xtask/literals.toml` that says from where. The programs that suites ask are read too, but for the names that our crates have as well.
- `cargo xtask words` refuses the words of a text that is cited by its numbers only (spec 003 FR14): eight in a row, or six in quotation marks. Say it in other words, with the section, or quote a text that may be quoted. What anybody would write gets a line with its reason in `xtask/words.toml`, which also says for each license whether its texts may be quoted.
- `cargo xtask readmes` compiles the examples of the READMEs, each block marked `lean` as a file of its own, and compares what their commands print with the comments right below them (spec 003 FR19). `cargo xtask readmes --update Compression` writes those comments in one of them; read what it wrote. An example that reads a file names it plainly, `"DejaVuSans.ttf"`, and `xtask/readmes.toml` says which file that is.
- `cargo xtask build --stock` has stock Lean build the libraries, in `target/stock/build/`. Whether a theorem is right is judged by that alone: `cargo xtask axioms` says what every theorem rests on, and `cargo xtask replay` has stock Lean's kernel check every module again. `cargo xtask replay --text` has every declaration checked from a text of it by `con-leche`, another checker, which takes two minutes with 174 processors and 1.2 GB on the disk. `cargo xtask compare-builds` says what is not the same in slean's build.
- `lake build` by hand works too. slean then keeps modules in files of its own, which `compare-builds` cannot read, so `cargo xtask` builds those again, with `SLEAN_PACK=0`. With that in your environment they are built once.
- A Lean program that reads outside of an array goes on with a default value. `LEAN_ABORT_ON_PANIC=1` in its environment ends it there instead, for `a[i]!` and `a.set!`. `ByteArray.get!` and `ByteArray.set!` say nothing outside of the bounds even with it, in both Leans, so write `bytes[i]!`, `bytes[i]?` or `bytes[i]` with its proof.
- A build of everything takes 2.2 GB of memory with one thread, 3.9 GB with four and 18 GB with 80; stock Lean's takes up to 4 GB for a module, and more for those in `xtask/large.toml`. A new one that takes more is refused: cut a long theorem by `decide` into one for each part of its cases, and a long module into several. With 8 threads it ends after one minute, and on a machine with 3 processors after six. Stock Lean's build of everything takes as long there, and 1.5 minutes with 174 processors. `cargo xtask` takes as many threads as there are processors and memory for; `LEAN_NUM_THREADS` says another number. `taskset` limits nothing in some containers, so try it with a program that counts before you believe a time.
- `cargo xtask conformance test262 language/statements/if` runs a slice of test262, or one file of it. Every run's result is in `target/conformance/`.
- A program that a check asks ends at its first panic, because Lean's compiled code would go on with a default value. The case is then `crash: the runner ended (signal: 6 (SIGABRT)): PANIC at outOfBounds …`, for a read outside of an array. Which definition read there, its backtrace says: `echo '<request>' | LEAN_ABORT_ON_PANIC=1 .lake/build/bin/<program>` writes that to the standard error, and `addr2line -f -e .lake/build/bin/<program> 0x1cd607` names the function at `(+0x1cd607)`. The first name with the definition's module in it is the one.
- `tests/expectations/test262/latest.txt` lists what runs, and every run that does not pass, under what it says. Anything else that does not pass fails a landing, and so does a line that is no longer true. `--update` writes it from a run with the cycle's budget, in which what is listed as `long` or `timeout` keeps its line unless its directory is named; `--last --update` writes it from the results of the last run. A commit that adds runs says why, after `Expectations:`.
- What the cycle's budget cuts short, `cargo xtask conformance test262 --budget release` runs with a billion steps, or with the limit that a test has in `tests/long-runs.toml`. With `--update` it measures them, each with up to 15 billion steps and 4 hours, and writes that file and the expectations, in which one that passes is `release` or `named` then; `--why <text>` says why the new ones take so long, and `--resume` goes on with a run that was cut off. Without a directory it runs those whose end nobody has seen.
- Long runs share the memory by what each has: half of what is free in the cycle, and nearly all of it with `--budget release`. In a container that does not say how much it may take, `cargo xtask` takes 60 GB for everything together; `LEAN_WEB_MEMORY` says another number, in megabytes.
- `cargo xtask conformance --report` is the scoreboard of the last run of everything: how many runs pass in each part, and every reason why others do not, with its count.
- `cargo xtask differential node` writes programs that nobody wrote, runs them in Node and on the semantics with V8's profile, and shows each difference as a program of a line or two, with what SpiderMonkey and JavaScriptCore do there. `differential spidermonkey` and `differential javascriptcore` compare those two with their profiles. `--case <file>` runs one again. How it writes them is `crates/differential/src/grammar.txt`, a line for each way to write something.
- `cargo xtask profiles` holds the programs of `tests/profiles/` to what they say each profile prints, on the semantics and on the three engines. For a new one, write the program with what the text asks for under `test262:`, commit it, and run `cargo xtask profiles --update <file>`: it adds what the engines print. What the semantics prints goes nowhere by itself. `// not yet:` names the profiles that do something else yet; they are in [disagreements.md](disagreements.md). A difference that nobody has explained says `// open since:`, with the date.
- `cargo xtask differential node --numbers` compares the exact Numbers with Node's on random calculations. It shows each difference as `--case` takes it, to try that one again.
- **WebGPU without a GPU:** the pinned Chromium comes with SwiftShader, which computes on the processor. Its headless shell takes it with `--enable-unsafe-webgpu --use-webgpu-adapter=swiftshader --use-angle=swiftshader`; with `--virtual-time-budget=100000000` and `--dump-dom <page>` it waits until the page has its answers, and prints it. The pinned Firefox takes the same SwiftShader as its Vulkan driver: `VK_ICD_FILENAMES` is the path of Chromium's `vk_swiftshader_icd.json`, the preferences `dom.webgpu.enabled` and `gfx.webgpu.ignore-blocklist` are on, and the system has `libvulkan.so.1`. With `devtools.console.stdout.content` on, what a page logs comes out at its standard output. A page from a `file:` address may use WebGPU in both. The pinned build of WebKit for Linux has no WebGPU.
- `cargo xtask pre-push` is everything fast, before a branch is handed over. It ends with `public-check`, which needs a list of private words that is not in the repository; `--no-public-check` leaves that to whoever pushes.

## Sub-projects

What a browser has besides JavaScript is in `subprojects/`, a folder for each part, with its own specs, libraries, data and tests, and each can be built and checked without the rest ([spec 060](../specs/060-sub-projects/spec.md)). `cargo xtask build Unicode`, `cargo xtask axioms Unicode` and `cargo xtask replay Unicode` are for one library, and `cargo xtask full-check --cycle --sub-project unicode` is everything there is to check in one folder.

- The commands that look at the whole repository find what is in the folders: `spec-check`, `files`, `deps`, `gen`, `spec-data`, `axioms` and `replay`. A new spec needs its line in `specs/README.md`.
- A landing builds the libraries with modules that the change reaches, by what imports what, and checks the axioms of their theorems. So a change to a sub-project asks for nothing of the others, unless they import what changed. A generator that writes the same as before reaches no module, and a new library in `lakefile.toml` reaches only its own.
- A crate goes into the sub-project's `crates/`, and says in its `Cargo.toml` what the tools need to know, so that nothing outside of the folder changes. The first crate of any sub-project adds `"subprojects/*/crates/*"` to the members in the root's `Cargo.toml`, which `files` asks for.
- A crate whose program generates Lean says where it writes, from the folder of the sub-project. It is called as `<package> gen` and `<package> gen --check`:

  ```toml
  [package.metadata.gen]
  writes = "lean/Unicode/Gen/"
  ```

  It also says which inputs it reads to write, `reads = ["unicode"]`, and `test-knowledge` has it write where it finds only those. So whoever wants the library fetches no more than that.

  A landing runs its check when the crate, the sub-project's `spec-data/` or a pinned input has changed. When the check reads something else too, such as the comments of the library, the crate says so: `checks = ["lean/Unicode/**.lean"]`, or from the root of the repository, `"/docs/open-points.md"`.

### A suite of a sub-project

`cargo xtask conformance crypto/cavp [<slice>]` runs a suite: cases that a crate reads from what others publish, each answered by a Lean program of the sub-project. The landing runs it when a change reaches that program, the crate or the sub-project's `tests/`, and both cycles have it. It takes four things:

1. **The crate** implements `conformance::Suite`: the suite's name, its cases, and whether an answer is right. Its `main` is `conformance::main(&[&Cavp])`. A case has an id that is a path, such as `sha2/SHA256ShortMsg/12`, and a slice is the beginning of ids. Cases that fail for the same reason are listed together, so a reason leaves out the numbers of the case. A case is one request, unless the suite's `converse` says otherwise: there a case can ask again with what it was told. A suite with more cases than a landing can wait for says in `of_a_landing` which ones it runs, mostly by `conformance::some_of_each`: of each kind of case the shortest, the longest and some between them. `--landing` runs those and says how many it leaves; the cycle has every case, and so has whoever runs the suite by hand.
2. **Its `Cargo.toml`** says which suites it has:

   ```toml
   [package.metadata.suites.cavp]
   runner = "lean-web-crypto"  # the Lean executable that answers
   inputs = ["cavp"]           # what it reads of external.toml; also in the version of the profiles, where that is another one
   landing = ["sha2"]          # the slices that a landing runs; everything without it, and nothing with []
   seconds = 60                # the most time for a case, and the most memory of the executable
   megabytes = 2048
   ```

3. **The Lean program** reads a line of JSON for each case, and answers it with a line. `Protocol.serve` in `lean/Protocol/` is the loop. Its modules are in `lean/Crypto/Run/`: they alone may import `Protocol`, and the library does not import them. It is a `[[lean_exe]]` of the lakefile, with `srcDir = "subprojects/crypto/lean"` and `root = "Crypto.Run.Main"`. An answer `{"unsupported": "<what>"}` counts as skipped, and `{"limit": "<which>"}` as a timeout.
   The crate's `cases` gets the directories of its inputs from `Inputs`: `directory("cavp")` is that of the version set, and `versions("unicode")` gives every version that the set has with its name, its own one and that of its profiles, so that a suite can have cases for both. On the command line the second one is `--input unicode@profiles=<directory>`.
4. **Its expectations** are in `subprojects/crypto/tests/expectations/cavp/latest.txt`. `--update` writes them from a first run, and works as for test262.

An input in `external.toml` says `used-by = ["conformance crypto/cavp"]`. A text that no program needs yet but `cargo xtask words`, which reads all of them, says `read-by = "people"` instead; what never changes says `latest = { fixed = "<why>" }`. A text that nobody can fetch says `by-hand = "<where a person gets it>"`, and `files` has the hash of each file in the place of its address; the library that is made from it, and what imports that, stay out of `defaultTargets` in `lakefile.toml` (spec 003 FR7). `cargo xtask fetch --sub-project crypto` brings only what one folder needs.

### A comparison of a sub-project

`cargo xtask differential compression/node` gives cases that nobody wrote to a Lean program of the sub-project and to a reference, and says where they differ. Both cycles look for something new this way, for the seconds that the crate says; what they find is listed, and does not make them red, for it was there before. A case that has to stay right goes into a suite. The crate says which comparisons it has:

```toml
[package.metadata.comparisons.node]
runner = "lean-web-compression"  # the Lean executable
inputs = ["node"]                # what it reads of external.toml, whose used-by says "differential compression/node"
seconds = 30                     # how long a cycle looks
```

Its program is called as `<package> compare node --runner <executable> --input node=<directory> --found <directory> --seed <n> --seconds <n>`, or with `--case <file>`, which runs only that one. What it finds it makes as small as it can, and leaves in the directory, which is empty when a search starts, in files that `--case` takes. It ends with 0 when all are alike, 1 when something is not, and 2 when it could not run.

## The cycle

`cargo xtask full-check --cycle` checks the commit that is checked out with everything there is: the inputs against their hashes, all that a landing can ask for, stock Lean's build of everything from nothing, its kernel's second look at every module (`replay`), another checker's look at every declaration (`replay --text`), and every suite with a budget large enough for its longest runs. On a machine with 3 processors it takes six minutes for M1's slices of test262.

What fails is searched for the commit that broke it. The search starts at the last commit that passed the same check in this checkout (`git for-each-ref refs/cycle` lists them), or at the one that `--good <commit>` names. It tries single tests and modules, not whole suites, in a second working tree at `target/cycle/tree`; what they wrote is in `target/cycle/logs/`, one file for each commit.
