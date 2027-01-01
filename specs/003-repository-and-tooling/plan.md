# Plan: repository and tooling (M1)

Lane: tooling. Order of work; each task names the requirements it serves and the test that shows it.

1. **Workspace skeleton** (FR1, FR3, FR5, FR6). `Cargo.toml`, `rust-toolchain.toml`, `xtask` with its command table; `lean-toolchain`, `lakefile.toml` with one library per directory of the layout. Shown by `xtask_help_names_specs`, `cargo xtask build`.
2. **`spec-check`** (FR6; specs/README.md; spec 006 FR3, FR7). Shown by unit tests with one malformed spec per rule, and by running it on this repository.
3. **`deps`** (FR2) and **`deps --external`** (FR4). Shown by unit tests on import headers and on each edge of FR2's graph, and by running both on this repository.
4. **`public-check`** (FR9). Shown by `public_check_refuses_listed_words` and `public_check_refuses_without_list`.
5. **`external.toml`, `versions.toml`, `crates/versions`, `fetch`** (FR7, FR12). Shown by `versions_toml_has_latest`, `cli_takes_versions_flag`, `cargo xtask fetch --verify`, `cargo xtask fetch --latest`.
6. **`axioms` and `replay`**: [plan of spec 005](../005-trust-and-soundness/plan.md).
7. **The test262 runner**: [plan of spec 004](../004-testing-and-conformance/plan.md).
8. **`pre-push`** (FR6, spec 002 FR2, FR7, FR9) and **`full-check --landing`** (spec 002 FR10, spec 004 FR10), which are one list of steps (`For` in `gates.rs`). Shown by unit tests of the commit message and file rules, by `a_hand_off_runs_what_its_landing_runs`, and by the wall time it prints.

## Decisions

- **`xtask` starts fast and depends on little.** It is the one command line everyone runs, so it must build when another crate does not. A tool with its own crate (`notation`) is run as a program (`cargo run -p notation -- gen …`), not linked in.
- **Every command comes from one table** (`COMMANDS` in `xtask/src/main.rs`): its options, its help and the requirements it serves. A command that is not built yet is not in the table, so nothing pretends to run (spec 002 FR13). Exit status: 0 passed, 1 found something wrong, 2 could not run.
- **A Lean library is every module in its directory** (`globs = ["X.+"]`), so a file cannot be left unbuilt by forgetting to import it. There are no hub files that import a whole library: import what you use.
- **No `module` headers in M1.** Lean's module system hides definitions from importing modules unless they are exposed, and spec 011 FR14 needs the kernel to unfold everything on the machine's path. A file with a `module` header cannot import one without, so this is one choice for the whole workspace.
- **`autoImplicit` is off** in every library: a misspelled name in a statement is an error, not a new variable.
- **`cargo xtask build` refuses warnings** (`lake build --wfail`), so a `sorry` fails it; `--allow-warnings` is for work in progress.
- **A commit says what kind it is by its words.** It names a requirement; it is a fix when its subject says `fix` or `bug`, or it has a `Sweep:` or `Soundness-Fix:` line, and then it needs a `Sweep:` line and an added test that starts with a citation; when it adds lines to an expectations file it needs an `Expectations:` line with a requirement or DIFFERENCES.md. `pre-push` and `full-check` check every commit since `origin/main`.
- **The map from paths to checks is `xtask/landing.toml`.** What is different from the base asks for what every rule that names it lists: files, crates by what they are built from, inputs by what reads them, modules by what imports them. A file without a rule fails the landing, and a test holds the map to every file of the repository. When nothing changed, `full-check --landing` runs everything in the map.
- **Code names no version.** `pre-push` refuses a string that is a version of `external.toml` in Rust or Lean code, outside tests and the records: files named `Release.lean` (what differs between releases of a program) or `Editions.lean` (the editions the Lean side holds). Tools ask `crates/versions`.
- **`gen` runs a list of generators, and owns the `Gen/` directories.** Each generator is a crate with one program, `<package> gen [--check]`, and one directory of its own; `xtask/src/generate.rs` lists them. `gen` runs them all and removes what none of them writes, because generated files are ignored by git and would stay behind when the branch changes, and Lake would build them. `build`, `axioms` and `replay` run `gen` first; the gates run it before `deps`, so that what is generated is held to the import rules too.
- **A change to a check runs that check.** The map lists the sources of the checks beside what they check: otherwise a change that breaks the axiom check would land as a change to Rust alone.
- **`public-check` runs where the list is, and reads every commit.** `pre-push` runs it, or with `--no-public-check` says that it did not; `full-check` leaves it to whoever pushes (spec 006 FR10). It reads the messages, names and added lines of each commit, and not the difference between the branch's ends: the history is public, so what one commit adds and the next removes is published. `--history` reads every commit there is, for when the list grows.
- **A public string excuses a match by its place.** `xtask/public.toml` lists strings that are public although an entry matches in them, each with its reason. A match passes only when it is inside such a string, written exactly so and standing by itself, or at the front of a name when the string ends with `*`: the names that a generator makes of one namespace are hundreds. Taking the strings out of a line before matching would be shorter, and would hide `a/b-secret` behind `a/b`. The check says how many matches passed, and refuses a public string that is no more than an entry.
- **The version set answers "where is this input" once.** `crates/versions` reads `external.toml` and `versions.toml`, and every tool asks it (spec 002 FR6).
- **One hash for every kind of source.** A version's hash covers the paths and contents of its directory, whether it came from git, single files or archives, so `fetch --verify` checks it without the network and without git.
- **`fetch` brings what is used.** Each input names the commands that read it (`used-by`); without arguments, `fetch` brings the inputs of the commands that exist and lists the others. `latest` in `versions.toml` is the one place that says what an input's default is.
- **Every input is listed, and only used ones are fetched.** `external.toml` has all the inputs of FR7 but the npm corpus, which `corpus --pick` lists later (spec 004 DEC-4). Programs are the builds for Linux on x86-64. Two browsers come as zip files and are kept as they are; the differential lane unpacks them.
- **An archive is a tar or a zip.** `fetch` unpacks both with what is inside of them: a link stays a link, and a program can be run. SpiderMonkey's and JavaScriptCore's shells are only published as zip files.
- **A build may be gone.** WebKit's server deletes a build of the shell after about six weeks, and nobody else publishes one that needs nothing else of the machine. `kept-for` in `external.toml` says so. A wrong hash is wrong for such an input too.

## Not in M1

`differential` for the web, `land`, `bench`, `layers --check`, `full-check --release`, `versions --check` beyond the `latest` set (FR13), the npm corpus (spec 004 DEC-4).
