#![forbid(unsafe_code)]
//! `node-source`: what Node's own JavaScript gets from C++, read from Node's source (spec 021 FR1, FR24).
//!
//! ```text
//! node-source gen [--check]
//! node-source coverage --input node-source=<directory> --input zig=<directory>
//! node-source compare libraries --runner <executable> --input <name>=<directory>… …
//! node-source reached
//! node-source list
//! ```
//!
//! `gen` reads the C++, follows the functions that register the bindings, and writes in `lean/Node/Gen/` what they have, and each library of C that Node is built with as Lean
//! functions, made from the tree that the pinned clang has of it (FR25). With `--check` it writes nothing and compares what is there with what it would write.
//!
//! `coverage` prints every unit of the text, a JSON object in a line of its own, with what holds it back (spec 004 FR25).
//!
//! `compare` holds the Lean of the libraries against their C (`cargo xtask differential libraries`).
//!
//! `reached` prints the place of each function that a program of Node reaches, with its names there, and every name that it uses of others, with whose it is.
//!
//! `list` prints how many functions, classes and constants each binding has, and how many of them `lib/` has the name of.
//!
//! Exit status: 0 all is well, 1 something was found, 2 could not run.

use std::path::Path;
use std::process::ExitCode;

use anyhow::{Context, Result, bail};
use node_source::clang::Clang;
use node_source::list::List;
use node_source::{clang, compared, config, functions, js, kept, lean, libraries, said, tree, units};
use versions::Versions;

/// Small functions of C++, each for one form of the language, with calls of them.
const FORMS: &str = "crates/node-source/tests/forms";

/// Programs of two files each, joined as a linker does it.
const JOINED: &str = "crates/node-source/tests/joined";

/// Calls of V8 in an addon, and the same calls in Lean with the lines that the addon prints.
#[cfg(test)]
const API: [&str; 2] = ["crates/node-source/tests/api.cc", "lean/NodeHost/ApiTest.lean"];

/// What the OpenSSL of the pinned Node says of itself: its names, its numbers and its texts.
const NAMES: &str = "spec-data/openssl/3.5.10/names.txt";

/// Calls of `std::filesystem` in a program, and the same calls in Lean with the lines that the program prints.
#[cfg(test)]
const FILESYSTEM: [&str; 2] = ["crates/node-source/tests/filesystem.cc", "lean/NodeHost/FilesystemTest.lean"];

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match run(&args) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(e) => {
            eprintln!("node-source: {e:#}");
            ExitCode::from(2)
        }
    }
}

/// Run a command at the root of the checkout; `false` when it found something wrong.
fn run(args: &[String]) -> Result<bool> {
    if let Some("coverage") = args.first().map(String::as_str) {
        let (inputs, others) = ::units::inputs(&args[1..])?;
        let of = |name: &str| {
            inputs
                .iter()
                .find(|(n, _)| n == name)
                .map(|(_, d)| d)
                .with_context(|| format!("`--input {name}=` is missing"))
        };
        if let Some(other) = others.first() {
            bail!("`coverage` has no option {other}");
        }
        let source = of(units::TEXT)?;
        // Whoever counts can write nothing in the repository.
        let scratch = std::env::temp_dir().join(format!("node-source-{}", std::process::id()));
        let lines = || -> Result<Vec<String>> {
            let (package, list) = (of(clang::PACKAGE)?, List::read(source)?);
            let refused = units::refused(&list);
            let program = kept::reached(package, source, &refused, || {
                functions::reached(&Clang::new(package, source, &scratch)?, source, &refused)
            })?;
            units::lines(&list, source, &program, &units::There::read()?)
        };
        let lines = lines();
        std::fs::remove_dir_all(&scratch).ok();
        lines?.iter().for_each(|line| println!("{line}"));
        return Ok(true);
    }
    if let Some("compare") = args.first().map(String::as_str) {
        return compared::main(&args[1..]);
    }
    let versions = Versions::load(Path::new("."))?;
    let set = versions.set("latest")?;
    let source = set.directory(units::TEXT)?;
    let list = || List::read(&source);
    let clang = || Clang::new(&set.directory(clang::PACKAGE)?, &source, &libraries::scratch(Path::new(".")));
    match args.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["gen"] => {
            let written = generated::write(Path::new(lean::DIRECTORY), &modules(&list()?, &clang()?)?)?;
            println!("Node {}: {written}", set.version(units::TEXT)?);
            Ok(true)
        }
        ["gen", "--check"] => generated::is_right(Path::new(lean::DIRECTORY), &modules(&list()?, &clang()?)?),
        // What the OpenSSL of the release says of itself, and what it answers to the calls of `tests/openssl`, as tests in Lean.
        ["openssl"] => {
            let (clang, node) = (clang()?, set.directory("node")?);
            let names = said::of_release(&clang, &node, said::NAMES)?;
            std::fs::write(NAMES, &names).with_context(|| format!("writing {NAMES}"))?;
            println!("{NAMES}: {} lines", names.lines().count());
            println!("{}", generated::write(Path::new(said::TESTS), &said::tests(&clang, &node)?)?);
            Ok(true)
        }
        // The files of `tests/forms` as tests in Lean.
        ["forms"] => {
            let clang = clang()?;
            println!("{}", generated::write(Path::new(tree::forms::DIRECTORY), &forms(&clang)?)?);
            Ok(true)
        }
        // One such file by its tree, whatever it asks for.
        ["forms", tree, calls, name, out] => {
            let (text, refused) =
                tree::forms::module(std::fs::File::open(tree)?, &std::fs::read_to_string(calls)?, name)?;
            std::fs::write(out, text)?;
            refused.iter().for_each(|(name, why)| println!("{name}: {why}"));
            Ok(true)
        }
        // Every function that a program of Node reaches, by its place, and every name of others that they use.
        ["reached"] => {
            let clang = clang()?;
            let program = functions::reached(&clang, &source, &units::refused(&list()?))?;
            for (place, function) in program.functions {
                let how = if function.is_refused { "\tonly through what is refused" } else { "" };
                println!("{place}\t{}{how}", function.names.into_iter().collect::<Vec<_>>().join(" "));
            }
            let of_c = clang.names_of_c()?;
            for (name, by) in program.of_others {
                println!("{}: {name}\t{by}", functions::owner_of(&name, &of_c).unwrap_or("nobody"));
            }
            Ok(true)
        }
        // The nodes of clang's tree that begin on a line, for `tools`.
        ["tree", file, line, depth] => tree::survey::show(clang()?.tree_of(file)?, line, depth.parse()?),
        // How much of each file is read whole, for `tools`.
        ["survey", out, ref rest @ ..] => {
            let clang = clang()?;
            let program = functions::reached(&clang, &source, &units::refused(&list()?))?;
            std::fs::create_dir_all(out)?;
            let files: Vec<(&String, &std::collections::BTreeSet<String>)> = program
                .of_files
                .iter()
                .filter(|(file, _)| {
                    config::is_of_the_program(file)
                        && (rest.is_empty() || rest.iter().any(|r| file.contains(r)))
                })
                .collect();
            println!("{} files", files.len());
            let done = processors::in_parallel(&files, |(file, roots)| -> Result<()> {
                let text = tree::survey::survey(clang.tree_of(file)?, file, roots)?;
                std::fs::write(Path::new(out).join(format!("{}.txt", file.replace('/', "_"))), text)?;
                Ok(())
            });
            for ((file, _), done) in files.iter().zip(done) {
                if let Err(why) = done {
                    println!("{file}: {why:#}");
                }
            }
            Ok(true)
        }
        ["list"] => {
            let asked = js::Asked::of(&set.directory("node")?)?;
            units::numbers(&list()?, &asked).iter().for_each(|line| println!("{line}"));
            Ok(true)
        }
        _ => bail!("the commands: gen [--check], coverage --input <text>=<directory>…, list"),
    }
}

/// The modules of the small programs in C++.
/// The functions of `tests/forms` and the programs of `tests/joined`, each as a module. clang calls a lambda by the whole path of its file, `(lambda at /home/a/crates/x.cc:3:9)`, and that is another one
/// wherever the repository lies: here it is the one from its top.
fn forms(clang: &Clang) -> Result<generated::Files> {
    let mut out = tree::forms::tests(Path::new(FORMS), |file| clang.tree_of_own(file))?;
    out.extend(tree::forms::joined(Path::new(JOINED), |file| clang.tree_of_own(file))?);
    let top = format!("{}/", std::env::current_dir()?.canonicalize()?.display());
    Ok(out.into_iter().map(|(name, text)| (name, text.replace(&top, ""))).collect())
}

/// Everything that is generated: the bindings, and the libraries of C.
fn modules(list: &List, clang: &Clang) -> Result<generated::Files> {
    let mut out = lean::modules(list)?;
    out.extend(libraries::modules(clang)?);
    Ok(out)
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use node_source::compare;

    use super::*;

    /// Go to where the program runs, from which it reads and names its files. The tests run beside each other in one process, which has one such directory: each goes there, by its whole name.
    fn go_to_the_root() {
        std::env::set_current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")).unwrap();
    }

    /// Node's source, and the directory of the library, the tests and the program, when both are there.
    fn inputs() -> Option<(PathBuf, PathBuf)> {
        go_to_the_root();
        let versions = Versions::load(Path::new(".")).unwrap();
        let set = versions.set("latest").unwrap();
        let both = (set.if_there(units::TEXT).unwrap(), set.if_there("node").unwrap());
        let (Some(source), Some(node)) = both else {
            eprintln!("not run: `node-source` or `node` has not been fetched");
            return None;
        };
        Some((source, node))
    }

    /// spec 021 FR1, FR24: of several functions with one name, the one that V8 is given takes a call: `New` of the class `BlockList` has two others, which C++ calls. A unit goes by its place, and a member whose
    /// function is in the program waits for no definition.
    #[test]
    fn members_lead_to_their_functions() {
        let Some((source, _)) = inputs() else { return };
        let list = List::read(&source).unwrap();
        let there = units::There::read().unwrap();
        // V8's headers have a function at each place that is said to be by hand.
        for ((place, _), own) in units::OF_HEADERS.iter().zip([" TryIntegralToSmi(", " Get("]) {
            let (file, line) = place.rsplit_once(':').unwrap();
            let text = std::fs::read_to_string(source.join(file)).unwrap();
            let line = text.lines().nth(line.parse::<usize>().unwrap() - 1).unwrap();
            assert!(there.lacks(place).is_some() && line.contains(own), "{place}: {line}");
        }
        let items = units::items(&list);
        let text = std::fs::read_to_string(source.join("src/node_sockaddr.cc")).unwrap();
        let line = text.lines().position(|line| {
            line.starts_with("void SocketAddressBlockListWrap::New(const FunctionCallbackInfo<Value>&")
        });
        let of = |name: &str| items.iter().find(|item| item.name == name).unwrap();
        let class = of("block_list.BlockList");
        let place = list.show(class.function.as_ref().unwrap().place.unwrap());
        assert_eq!(place, format!("src/node_sockaddr.cc:{}", line.unwrap() + 1));
        // A value that C++ makes goes by the function that puts it into its binding.
        let made = of("fs.statValues");
        assert!(there.lacks(&list.show(made.by.unwrap())).is_some(), "{made:?}");
        // What nobody has made is refused, and nothing else.
        let is_there = |item: &units::Item| {
            let place = item.by.or(item.function.as_ref().and_then(|f| f.place));
            place.is_some_and(|place| there.lacks(&list.show(place)).is_some())
        };
        let others = items.iter().filter(|item| !matches!(item.sort, units::Sort::Constants(_)));
        let open: Vec<&str> =
            others.filter(|item| !item.is_refused() && !is_there(item)).map(|item| &*item.name).collect();
        assert_eq!(open, [""; 0]);
    }

    /// spec 021 FR1, FR24: the bindings that are read from Node's C++ are those of the pinned program, with every name, value and attribute.
    #[test]
    fn bindings_are_the_programs() {
        let Some((source, node)) = inputs() else { return };
        let list = List::read(&source).unwrap();
        assert!(list.bindings.bindings.len() > 60 && units::items(&list).len() > 1400);
        assert_eq!(
            compare::differences(&list, &said::program(&node).unwrap()).unwrap(),
            Vec::<String>::new()
        );
    }

    /// spec 021 FR25: the small functions of `tests/forms` are in Lean as clang's tree has them now, and there each call is held to the answer of the compiled program.
    #[test]
    fn forms_are_as_the_compiler_has_them() {
        go_to_the_root();
        let versions = Versions::load(Path::new(".")).unwrap();
        let set = versions.set("latest").unwrap();
        let both = (set.if_there(units::TEXT).unwrap(), set.if_there(clang::PACKAGE).unwrap());
        let (Some(source), Some(package)) = both else {
            eprintln!("not run: `node-source` or `zig` has not been fetched");
            return;
        };
        let scratch = std::env::temp_dir().join(format!("node-source-forms-{}", std::process::id()));
        let clang = Clang::new(&package, &source, &scratch).unwrap();
        let files = forms(&clang).unwrap();
        std::fs::remove_dir_all(&scratch).ok();
        assert_eq!(files.len(), 13);
        // What another machine writes is the same.
        let of_this_machine: Vec<_> = files.iter().filter(|(_, text)| text.contains(" at /")).collect();
        assert!(of_this_machine.is_empty(), "{:?}", of_this_machine.first());
        let wrong = generated::check(Path::new(tree::forms::DIRECTORY), &files).unwrap();
        assert_eq!(wrong, Vec::<String>::new(), "`cargo run -p node-source -- forms` writes them");
    }

    /// spec 021 FR26: V8's functions give C++ in the pinned program what the same calls are held to in Lean (`NodeHost.ApiTest`).
    #[test]
    fn the_release_gives_these_lines() {
        let Some(said) = with_the_release("api", |clang, node| said::of_release(clang, node, API[0])) else {
            return;
        };
        let lines: Vec<String> = said.lines().map(|line| format!("  {line:?}")).collect();
        let wanted = format!("def wanted : List String := [\n{}]\n", lines.join(",\n"));
        assert!(lines.len() > 20 && std::fs::read_to_string(API[1]).unwrap().contains(&wanted), "{wanted}");
    }

    /// What is made with the compiler and the release, when both are there. `name` is for what it writes meanwhile.
    fn with_the_release<T>(name: &str, make: impl FnOnce(&Clang, &Path) -> Result<T>) -> Option<T> {
        let (source, node) = inputs()?;
        let set = Versions::load(Path::new(".")).unwrap();
        let Some(package) = set.set("latest").unwrap().if_there(clang::PACKAGE).unwrap() else {
            eprintln!("not run: `zig` has not been fetched");
            return None;
        };
        let scratch = std::env::temp_dir().join(format!("node-source-{name}-{}", std::process::id()));
        let made = Clang::new(&package, &source, &scratch).and_then(|clang| make(&clang, &node));
        std::fs::remove_dir_all(&scratch).ok();
        Some(made.unwrap())
    }

    /// spec 021 FR25: the names, the numbers and the texts of OpenSSL that we have are those that the release gives.
    #[test]
    fn the_release_says_this_of_openssl() {
        let said = with_the_release("names", |clang, node| said::of_release(clang, node, said::NAMES));
        let Some(said) = said else { return };
        assert!(said.lines().count() > 3000);
        let ours = std::fs::read_to_string(NAMES).unwrap();
        for (ours, theirs) in ours.lines().zip(said.lines()) {
            assert_eq!(ours, theirs);
        }
        assert_eq!(ours.lines().count(), said.lines().count());
    }

    /// spec 021 FR25: what OpenSSL answers in the release is what the same calls are held to in Lean, which is made from the same file (`NodeHost.Calls`).
    #[test]
    fn the_release_answers_these_calls() {
        let Some(files) = with_the_release("calls", said::tests) else { return };
        // And nothing of the machine that it was made on: another one has to write the same.
        let here = std::env::current_dir().unwrap().canonicalize().unwrap().display().to_string();
        for (file, text) in &files {
            assert!(!text.contains(&here), "{file} says where the checkout is");
        }
        let wrong = generated::check(Path::new(said::TESTS), &files).unwrap();
        assert_eq!(wrong, Vec::<String>::new(), "`cargo run -p node-source -- openssl` writes them");
    }

    /// spec 021 FR25: `std::filesystem` of GNU's library gives what the same calls are held to in Lean (`NodeHost.FilesystemTest`), with the system's own compiler, for the pinned one has another library.
    #[test]
    fn the_library_gives_these_lines() {
        go_to_the_root();
        let scratch = std::env::temp_dir().join(format!("node-source-filesystem-{}", std::process::id()));
        std::fs::create_dir_all(scratch.join("r")).unwrap();
        let program = scratch.join("program");
        let compiler = std::env::var("CXX").unwrap_or_else(|_| "c++".to_string());
        let made = std::process::Command::new(&compiler)
            .args(["-std=c++20", "-o"])
            .arg(&program)
            .arg(FILESYSTEM[0])
            .output();
        if !made.as_ref().is_ok_and(|made| made.status.success()) {
            eprintln!("not run: `{compiler}` makes no program of C++20 here");
            return;
        }
        let output = std::process::Command::new(&program).arg(scratch.join("r")).output().unwrap();
        std::fs::remove_dir_all(&scratch).ok();
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        let lines: Vec<String> =
            String::from_utf8(output.stdout).unwrap().lines().map(|line| format!("  {line:?}")).collect();
        let wanted = format!("def expected : List String := [\n{}]\n", lines.join(",\n"));
        assert!(
            lines.len() > 50 && std::fs::read_to_string(FILESYSTEM[1]).unwrap().contains(&wanted),
            "{wanted}"
        );
    }

    /// spec 021 FR25: a function that is said to let the processor only wait has nothing but that instruction on x86-64, as the source has it.
    #[test]
    fn what_only_waits_does_nothing_else() {
        go_to_the_root();
        let set = Versions::load(Path::new(".")).unwrap();
        let Some(source) = set.set("latest").unwrap().if_there(units::TEXT).unwrap() else {
            eprintln!("not run: `node-source` has not been fetched");
            return;
        };
        for (name, file, asm) in config::PAUSES {
            let text = std::fs::read_to_string(source.join(file)).unwrap();
            let (_, body) = text.split_once(&format!("static void {name}(void) {{\n")).unwrap();
            let body = body.split_once("\n}\n").unwrap().0;
            assert!(body.starts_with(asm), "{name}: {body}");
            // The other branches are for other processors.
            let rest = body[asm.len()..].lines().next().unwrap();
            assert_eq!(rest.trim(), "/* a.k.a. PAUSE */", "{name}");
            assert!(body[asm.len()..].lines().nth(1).unwrap().starts_with("#elif "), "{name}");
        }
    }

    /// spec 021 FR25: a function that is said to keep what nobody has written does nothing with it but put it back.
    #[test]
    fn what_is_kept_is_put_back() {
        go_to_the_root();
        let set = Versions::load(Path::new(".")).unwrap();
        let Some(source) = set.set("latest").unwrap().if_there(units::TEXT).unwrap() else {
            eprintln!("not run: `node-source` has not been fetched");
            return;
        };
        for config::PutBack { name, file, begins, saved, steps, .. } in config::PUT_BACK {
            let text = std::fs::read_to_string(source.join(file)).unwrap();
            let (_, body) = text.split_once(begins).unwrap();
            let mut body = body.split_once("\n}\n").unwrap().0.to_string();
            for step in *steps {
                assert_eq!(body.matches(step).count(), 1, "{name}");
                body = body.replace(step, "");
            }
            assert_eq!(body.matches(saved).count(), 1, "{name}: only its declaration is left");
        }
    }

    /// spec 021 FR1, FR24: the functions that take only objects of their class as `this` are those of the pinned program that refuse any other.
    #[test]
    fn receivers_are_the_programs() {
        let Some((source, node)) = inputs() else { return };
        let list = List::read(&source).unwrap();
        assert!(units::items(&list).iter().filter(|i| i.receiver.is_some()).count() > 600);
        assert_eq!(compare::receivers(&list, &said::program(&node).unwrap()).unwrap(), Vec::<String>::new());
    }

    /// What `lib/` asks for and the release has not, where `undefined` is the answer that it gets.
    const NOT_THERE: &[(&str, &str)] = &[
        ("builtins.configs", "`lib/internal/legacy/processbinding.js` asks for a name that it had before"),
        ("config.hasSmallICU", "the release has all of ICU"),
        ("fs.handleToFd", "for Windows"),
        ("process_methods.resetStdioForTesting", "`lib/` sets it itself"),
        (
            "uv.UV_DIRENT_",
            "they are in `constants.fs`: a mistake of `lib/internal/vfs/providers/composable.js`",
        ),
        ("uv.errmap", "`lib/` sets it itself"),
        ("dtls.", "`process.features.dtls` is false"),
        ("quic.", "`process.features.quic` is false"),
    ];

    /// spec 021 FR1: every member that `lib/` takes from a binding is in the list, or its absence is known.
    #[test]
    fn what_lib_asks_for_is_there() {
        let Some((source, node)) = inputs() else { return };
        let list = List::read(&source).unwrap();
        let asked = js::Asked::of(&node).unwrap();
        assert!(asked.members.len() > 60);
        let mut missing = Vec::new();
        for (binding, paths) in &asked.members {
            let object = list
                .bindings
                .bindings
                .iter()
                .find(|b| b.name == *binding)
                .map(|b| &list.bindings.objects[b.object]);
            for path in paths.keys() {
                let first = path.split('.').next().unwrap_or(path);
                let name = format!("{binding}.{first}");
                let is_there = object.is_some_and(|o| o.members.iter().any(|m| m.key.show() == first));
                if !is_there && !NOT_THERE.iter().any(|(known, _)| name.starts_with(known)) {
                    missing.push(name);
                }
            }
        }
        assert_eq!(missing, Vec::<String>::new());
    }
}
