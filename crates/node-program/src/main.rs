#![forbid(unsafe_code)]
//! `node-program`: Node's own C++ as one program in Lean, `lean/NodeProgram/Gen/` (spec 021 FR25).
//!
//! ```text
//! node-program gen
//! node-program gen --check [--whole]
//! ```
//!
//! `gen` has the pinned clang read each file of `src/` that a program of Node reaches something in, and those of libuv, HdrHistogram, ncrypto, merve and nbytes. Each becomes Lean by itself, and then they are joined as a
//! linker does it (`node_source::tree::linked`). A function that isn't read whole is an error, but for those of `STOPS`.
//!
//! That takes a minute and more on all processors, so whoever checks a change goes by a number: beside the modules, `made-from.txt` has the hash of everything that the program is made from, and that of what
//! was made. `--check` compares both with what is there now, in less than a second; `--check --whole` makes all of it again and compares each file, for the cycle (spec 003 FR8).
//!
//! Exit status: 0 all is well, 1 something was found, 2 could not run.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use anyhow::{Context, Result, bail, ensure};
use generated::Files;
use node_source::clang::{self, Clang};
use node_source::list::List;
use node_source::owners::Owners;
use node_source::tree::linked;
use node_source::{config, functions, kept, units};
use sha2::{Digest as _, Sha256};
use versions::{VersionSet, Versions};

/// Where the program is, and the names of its modules.
const DIRECTORY: &str = "lean/NodeProgram/Gen";
const NAMESPACE: &str = "NodeProgram.Gen";

/// Beside the modules: what they were made from, and what was made; and what of C++'s own library the program calls and nobody has written yet.
const MADE_FROM: &str = "made-from.txt";

/// The file with what the program calls of others.
const OUTSIDE: &str = "outside.txt";

/// The virtual functions that V8 calls of objects that C++ gives it, by their names for the linker.
const ASKED_BY_OTHERS: &[&str] = &[
    // `Platform::GetForegroundTaskRunner(Isolate *, TaskPriority)`
    "_ZN2v88Platform23GetForegroundTaskRunnerEPNS_7IsolateENS_12TaskPriorityE",
    // `ValueSerializer::Delegate`: `HasCustomHostObject`, `IsHostObject`, `WriteHostObject`, `GetSharedArrayBufferId` and `ThrowDataCloneError`
    "_ZN2v815ValueSerializer8Delegate19HasCustomHostObjectEPNS_7IsolateE",
    "_ZN2v815ValueSerializer8Delegate12IsHostObjectEPNS_7IsolateENS_5LocalINS_6ObjectEEE",
    "_ZN2v815ValueSerializer8Delegate15WriteHostObjectEPNS_7IsolateENS_5LocalINS_6ObjectEEE",
    "_ZN2v815ValueSerializer8Delegate22GetSharedArrayBufferIdEPNS_7IsolateENS_5LocalINS_17SharedArrayBufferEEE",
    "_ZN2v815ValueSerializer8Delegate19ThrowDataCloneErrorENS_5LocalINS_6StringEEE",
    // `ValueDeserializer::Delegate`: `ReadHostObject` and `GetSharedArrayBufferFromId`
    "_ZN2v817ValueDeserializer8Delegate14ReadHostObjectEPNS_7IsolateE",
    "_ZN2v817ValueDeserializer8Delegate26GetSharedArrayBufferFromIdEPNS_7IsolateEj",
];

/// The types of functions that others call, in Lean, where the C++ itself may call none of that type: V8's callbacks (`v8-callbacks.h`, `v8-template.h`, `v8-script.h`), and what the system calls. What a function
/// gives by value has a place before the other parameters.
const CALLED_BY_OTHERS: &[linked::Signature] = &[
    // `atexit`, `pthread_once`, `pthread_atfork`, and what stands before `main`.
    (&[], "Unit"),
    // A handler of signals.
    (&["Int32"], "Unit"),
    (&["Int32", "Ptr", "Ptr"], "Unit"),
    // `FunctionCallback`, `PromiseRejectCallback`, `MicrotaskCallback`, `WeakCallbackInfo<T>::Callback`, and the enumerators.
    (&["Ptr"], "Unit"),
    // `AbortOnUncaughtExceptionCallback`
    (&["Ptr"], "Bool"),
    // A thread.
    (&["Ptr"], "Ptr"),
    // `AccessorNameGetterCallback`, `MessageCallback`, `InterruptCallback`, `FatalErrorCallback`, `OOMErrorCallback`, `HostCreateShadowRealmContextCallback`
    (&["Ptr", "Ptr"], "Unit"),
    // `AllowWasmCodeGenerationCallback`
    (&["Ptr", "Ptr"], "Bool"),
    // `AccessorNameSetterCallback`, `HostInitializeImportMetaObjectCallback`, `BuildEmbedderGraphCallback`, `SyntheticModuleEvaluationSteps`
    (&["Ptr", "Ptr", "Ptr"], "Unit"),
    // `PrepareStackTraceCallback`
    (&["Ptr", "Ptr", "Ptr", "Ptr"], "Unit"),
    // `ResolveModuleCallback`
    (&["Ptr", "Ptr", "Ptr", "Ptr", "Ptr"], "Unit"),
    // `HostImportModuleDynamicallyCallback`, and with a phase
    (&["Ptr", "Ptr", "Ptr", "Ptr", "Ptr", "Ptr"], "Unit"),
    (&["Ptr", "Ptr", "Ptr", "Ptr", "Ptr", "Int32", "Ptr"], "Unit"),
    // `ResolveModuleByIndexCallback`
    (&["Ptr", "Ptr", "UInt64", "Ptr"], "Unit"),
    // `ModifyCodeGenerationFromStringsCallback2`
    (&["Ptr", "Ptr", "Ptr", "Bool"], "Unit"),
    // The handlers of named and of indexed properties.
    (&["Ptr", "Ptr"], "UInt32"),
    (&["Ptr", "Ptr", "Ptr"], "UInt32"),
    (&["UInt32", "Ptr"], "UInt32"),
    (&["UInt32", "Ptr", "Ptr"], "UInt32"),
    // `Array::IterationCallback`
    (&["UInt32", "Ptr", "Ptr"], "Int32"),
    // `GCCallbackWithData`, `NearHeapLimitCallback`
    (&["Ptr", "UInt32", "UInt32", "Ptr"], "Unit"),
    (&["Ptr", "UInt64", "UInt64"], "UInt64"),
    // `PromiseHook`
    (&["Int32", "Ptr", "Ptr"], "Unit"),
    // `BackingStore::DeleterCallback`
    (&["Ptr", "UInt64", "Ptr"], "Unit"),
    // The functions of a kind of OpenSSL's BIO (`BIO_meth_set_ctrl`; the types of the others are there already).
    (&["Ptr", "Int32", "Int64", "Ptr"], "Int64"),
    (&["Ptr", "Ptr", "Int32"], "Int32"),
    (&["Ptr", "Ptr"], "Int32"),
    (&["Ptr"], "Int32"),
    // Who takes the lines of `ERR_print_errors_cb`, and `pem_password_cb`.
    (&["Ptr", "UInt64", "Ptr"], "Int32"),
    (&["Ptr", "Int32", "Int32", "Ptr"], "Int32"),
    // Who hears how far a search for a prime is (`BN_GENCB_set`).
    (&["Int32", "Int32", "Ptr"], "Int32"),
    // What TLS asks or tells: `SSL_set_verify`; `SSL_CTX_set_client_hello_cb` and `SSL_CTX_set_tlsext_servername_callback`; `SSL_CTX_sess_set_get_cb`; `SSL_CTX_set_alpn_select_cb`;
    // `SSL_CTX_set_tlsext_ticket_key_evp_cb`; `SSL_set_info_callback`; `SSL_set_msg_callback`; `SSL_set_psk_client_callback`, `SSL_set_psk_server_callback`.
    (&["Int32", "Ptr"], "Int32"),
    (&["Ptr", "Ptr", "Ptr"], "Int32"),
    (&["Ptr", "Ptr", "Int32", "Ptr"], "Ptr"),
    (&["Ptr", "Ptr", "Ptr", "Ptr", "UInt32", "Ptr"], "Int32"),
    (&["Ptr", "Ptr", "Ptr", "Ptr", "Ptr", "Int32"], "Int32"),
    (&["Ptr", "Int32", "Int32"], "Unit"),
    (&["Int32", "Int32", "Int32", "Ptr", "UInt64", "Ptr", "Ptr"], "Unit"),
    (&["Ptr", "Ptr", "Ptr", "UInt32", "Ptr", "UInt32"], "UInt32"),
    (&["Ptr", "Ptr", "Ptr", "UInt32"], "UInt32"),
];
const TO_WRITE: &str = "to-write.txt";

/// The owner of C++'s library in what comes from outside (`Owners::whose`).
const OF_CPP: &str = "cpp";

/// What stops in the program because nobody has written it yet, by its name in C++ and why. All of it is C++'s own library (spec 021 FR25), and none of it Node's. `gen` refuses anything else that stops, and a line
/// of this list that nothing needs.
const STOPS: &[(&str, &str)] = &[
    // `node --run` puts quotes around the arguments of a script with these.
    ("std::basic_regex::__parse", "a base of Whole('Int32')"),
    (
        "std::regex_replace",
        "the constructor `void (std::__wrap_iter<const char *>, std::__wrap_iter<const char *>, const regex_type &, regex_constants::match_flag_type)` of `__wrap_iter`",
    ),
];

/// What the program is made by, beside its inputs: the crate that reads C++, this one, and C++'s library by hand, whose comments say which function there is for which call.
const MADE_BY: &[&str] = &["crates/node-source/src", "crates/node-program/src", "lean/Node/Cpp/Std"];

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match run(&args.iter().map(String::as_str).collect::<Vec<_>>()) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(e) => {
            eprintln!("node-program: {e:#}");
            ExitCode::from(2)
        }
    }
}

/// Run a command at the root of the checkout; `false` when it found something wrong.
fn run(args: &[&str]) -> Result<bool> {
    let root = Path::new(".");
    let versions = Versions::load(root)?;
    let set = versions.set("latest")?;
    let directory = root.join(DIRECTORY);
    let from = made_from(root, &versions, &set)?;
    match args {
        ["gen"] => {
            // The same from the same: nobody waits for that.
            if wrong(&directory, &from)?.is_empty() {
                println!("node-program: as it was made from the same");
                return Ok(true);
            }
            let written = generated::write(&directory, &make(&set, &from)?)?;
            println!("node-program: {written}");
            Ok(true)
        }
        ["gen", "--check"] => {
            let wrong = wrong(&directory, &from)?;
            wrong.iter().for_each(|line| println!("{line}"));
            Ok(wrong.is_empty())
        }
        ["gen", "--check", "--whole"] => generated::is_right(&directory, &make(&set, &from)?),
        _ => bail!("the commands: gen, gen --check, gen --check --whole"),
    }
}

/// Everything that is in the directory: the modules, the list of the places that they have, and what all of it was made from.
fn make(set: &VersionSet<'_>, from: &str) -> Result<Files> {
    let scratch = std::env::temp_dir().join(format!("node-program-{}", std::process::id()));
    let made = make_in(&set.directory(units::TEXT)?, &set.directory(clang::PACKAGE)?, &scratch);
    std::fs::remove_dir_all(&scratch).ok();
    let mut files = made?;
    let made = hash_of(files.iter().map(|(name, text)| (name.as_str(), text.as_bytes())));
    files.insert(MADE_FROM.to_string(), says(from, &made));
    Ok(files)
}

fn make_in(source: &Path, package: &Path, scratch: &Path) -> Result<Files> {
    let clang = Clang::new(package, source, scratch)?;
    let refused = units::refused(&List::read(source)?);
    let program = kept::reached(package, source, &refused, || functions::reached(&clang, source, &refused))?;
    let owners = Owners::of(&program, clang.names_of_c()?);
    let files: Vec<(&String, &BTreeSet<String>)> =
        program.of_files.iter().filter(|(file, _)| config::is_of_the_program(file)).collect();
    let parts = processors::in_parallel(&files, |(file, names)| {
        linked::part(clang.tree_of(file)?, file, Some(names), owners.closed())
            .with_context(|| file.to_string())
    });
    let parts = parts.into_iter().collect::<Result<Vec<_>>>()?;
    let whole = linked::link(parts, |name| owners.whose(name), CALLED_BY_OTHERS, ASKED_BY_OTHERS)?;
    let stops = whole.stops().into_iter().map(|(f, why)| (f.of.clone(), why, f.place.clone()));
    hold(&stops.collect::<Vec<_>>(), STOPS)?;
    let outside = outside(&whole);
    let places = places_in(HAS, whole.functions.iter().map(|f| f.place.as_str()));
    // A place can have several functions, one for each thing that a template is filled in with: one that something calls is enough.
    let is_called = whole.is_called();
    let called: BTreeSet<&str> = whole
        .functions
        .iter()
        .zip(&is_called)
        .filter(|(_, is)| **is)
        .map(|(f, _)| begins(&f.place))
        .collect();
    let uncalled =
        whole.functions.iter().map(|f| f.place.as_str()).filter(|place| !called.contains(begins(place)));
    let uncalled = places_in(WAITS, uncalled);
    let of_cpp = whole.outside.iter().filter(|((of, _), _)| of == OF_CPP);
    let to_write = to_write(of_cpp.map(|((_, name), of)| (name.as_str(), of.whole.as_str())));
    let mut files = whole.modules(NAMESPACE, linked::module_of)?;
    files.insert(units::PLACES.to_string(), places);
    files.insert(units::UNCALLED.to_string(), uncalled);
    files.insert(TO_WRITE.to_string(), to_write);
    files.insert(OUTSIDE.to_string(), outside);
    Ok(files)
}

/// What the program calls of others, for whoever writes what answers: the owner, its name in Lean and in C++, its type in C++, and the types of its parameters and of what it gives in Lean.
fn outside(whole: &linked::Whole) -> String {
    let mut out = String::from(
        "# What Node's C++ calls of others (spec 021 FR25), with a tab between: whose it is, its name in Lean, its name in C++, its type there, and in Lean its parameters and what it gives. `cargo xtask gen node-program` writes this.\n",
    );
    for ((of, name), o) in &whole.outside {
        let (types, ret) = (o.types.join(" "), o.ret);
        writeln!(out, "{of}\t{name}\t{}\t{}\t{types}\t{ret}", o.whole, o.declared.trim())
            .expect("a text takes everything");
    }
    out
}

/// What of C++'s own library is to be written, each on a line: what stops in the middle of a function, and what the program asks of somebody else until then, by its name in `OutsideCpp`.
fn to_write<'a>(of_cpp: impl Iterator<Item = (&'a str, &'a str)>) -> String {
    let mut out = String::from(
        "# What the program calls of C++'s own library and nobody has written yet (spec 021 FR25). `cargo xtask gen node-program` writes this.\n# These stop where they are called, each with why:\n",
    );
    for (of, why) in STOPS {
        writeln!(out, "{of}: {why}").expect("a text takes everything");
    }
    out += "# These come from outside, by their names in `OutsideCpp`:\n";
    for (name, of) in of_cpp {
        writeln!(out, "{of}: {name}").expect("a text takes everything");
    }
    out
}

/// What stops is what the list says, and nothing of the list is left over. Each that stops is there with its name in C++, why, and its place.
fn hold(stops: &[(String, String, String)], list: &[(&str, &str)]) -> Result<()> {
    let is_listed = |(of, why, _): &&(String, String, String)| list.contains(&(of.as_str(), why.as_str()));
    let other: Vec<String> = stops
        .iter()
        .filter(|stop| !is_listed(stop))
        .map(|(of, why, place)| format!("`{of}` ({place}): {why}"))
        .collect();
    ensure!(other.is_empty(), "not read whole: {}", other.join("; "));
    let is_needed = |(of, why): &&(&str, &str)| stops.iter().any(|(own, its, _)| own == of && its == why);
    let left: Vec<&str> = list.iter().filter(|line| !is_needed(line)).map(|(of, _)| *of).collect();
    ensure!(left.is_empty(), "in STOPS, and nothing stops there any more: {}", left.join(", "));
    Ok(())
}

/// What the two lists of places say at their top.
const HAS: &str =
    "The functions of Node that the modules here have: for each file the lines where they begin.";
const WAITS: &str = "Those of them that nothing in the program comes to, in the same form: they are for somebody who isn't there yet, such as what c-ares gets to call back. `cargo xtask callers --apart` holds this to what Lean says.";

/// Where the function of a place begins. A piece of one has the line of its own behind that.
fn begins(place: &str) -> &str {
    place.split(' ').next().unwrap_or_default()
}

/// `src/node_file.cc: 390 401`: the lines where the functions of each file begin.
fn places_in<'a>(what: &str, all: impl Iterator<Item = &'a str>) -> String {
    let mut lines: BTreeMap<&str, BTreeSet<u32>> = BTreeMap::new();
    for place in all {
        let own = begins(place);
        if let Some((file, line)) = own.rsplit_once(':')
            && let Ok(line) = line.parse()
            && ["src/", "deps/"].iter().any(|top| file.starts_with(top))
        {
            lines.entry(file).or_default().insert(line);
        }
    }
    let mut out = format!("# {what} `cargo xtask gen node-program` writes this.\n");
    for (file, own) in lines {
        let own: Vec<String> = own.iter().map(ToString::to_string).collect();
        writeln!(out, "{file}: {}", own.join(" ")).expect("a text takes everything");
    }
    out
}

fn says(from: &str, made: &str) -> String {
    format!(
        "# What the files here were made from, and what was made, each as one number. `cargo xtask gen node-program` writes this.\nmade from {from}\nmade {made}\n"
    )
}

/// What is not as `gen` has left it: the program itself, or what it was made from.
fn wrong(directory: &Path, from: &str) -> Result<Vec<String>> {
    let there = std::fs::read_to_string(directory.join(MADE_FROM)).unwrap_or_default();
    let files = files_below(directory)?;
    let own = files.iter().filter(|(name, _)| name != MADE_FROM);
    let now = says(from, &hash_of(own.map(|(name, text)| (name.as_str(), text.as_slice()))));
    let is_same = |line: &&str| line.starts_with('#') || there.lines().any(|old| old == *line);
    let lines = now.lines().filter(|line| !is_same(line));
    let what = |line: &str| match line.starts_with("made from ") {
        true => "was made from something else than there is now",
        false => "is not what was made",
    };
    Ok(lines
        .map(|line| format!("{DIRECTORY} {}: `cargo xtask gen node-program` writes it", what(line)))
        .collect())
}

/// What the program is made from, as one number: the two inputs by the hashes that they are pinned with, and the texts of what makes it.
fn made_from(root: &Path, versions: &Versions, set: &VersionSet<'_>) -> Result<String> {
    let mut all: Vec<(String, Vec<u8>)> = Vec::new();
    for input in [units::TEXT, clang::PACKAGE] {
        all.push((input.to_string(), pinned(versions, set, input)?.into()));
    }
    for directory in MADE_BY {
        let own = files_below(&root.join(directory))?;
        all.extend(own.into_iter().map(|(name, text)| (format!("{directory}/{name}"), text)));
    }
    Ok(hash_of(all.iter().map(|(name, text)| (name.as_str(), text.as_slice()))))
}

/// The hash that an input is pinned with, whether it is here or not.
fn pinned<'a>(versions: &'a Versions, set: &VersionSet<'_>, input: &str) -> Result<&'a str> {
    let version = set.version(input)?;
    let own = versions.inputs().find(|(name, _)| *name == input);
    let pin = own.and_then(|(_, own)| own.versions.get(version));
    Ok(&pin.with_context(|| format!("external.toml has no version {version} of `{input}`"))?.hash)
}

/// The files below a directory with what is in them, in the order of their names; none when it is not there.
fn files_below(directory: &Path) -> Result<Vec<(String, Vec<u8>)>> {
    let names: Vec<PathBuf> = generated::there(directory)?.into_iter().map(PathBuf::from).collect();
    let read = |name: &PathBuf| -> Result<(String, Vec<u8>)> {
        let path = directory.join(name);
        let text = std::fs::read(&path).with_context(|| format!("reading {}", path.display()))?;
        Ok((name.display().to_string(), text))
    };
    processors::in_parallel(&names, read).into_iter().collect()
}

/// A number for texts with their names, in this order.
fn hash_of<'a>(all: impl Iterator<Item = (&'a str, &'a [u8])>) -> String {
    let mut hash = Sha256::new();
    for part in all.flat_map(|(name, text)| [name.as_bytes(), text]) {
        hash.update((part.len() as u64).to_le_bytes());
        hash.update(part);
    }
    hash.finalize().iter().map(|byte| format!("{byte:02x}")).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 021 FR25: the list has each function of Node by the line where it begins, once, whatever pieces it is in; what this program made itself and what C++'s library has is not in it.
    #[test]
    fn places_are_those_of_node() {
        let all = [
            "src/node_file.cc:390",
            "src/node_file.cc:390 :395",
            "src/api/hooks.cc:12",
            "deps/ncrypto/ncrypto.cc:7",
            "__memory/unique_ptr.h:3",
            "made here",
            "src/node_file.cc:12",
        ];
        let lines: Vec<String> =
            places_in(HAS, all.into_iter()).lines().skip(1).map(str::to_string).collect();
        assert_eq!(lines, ["deps/ncrypto/ncrypto.cc: 7", "src/api/hooks.cc: 12", "src/node_file.cc: 12 390"]);
    }

    /// What a text says between `"../` and the byte behind it, as `src/node_file.cc:390`: what Node prints when a check fails there.
    fn places_of_checks(text: &[u8], start: &[u8], end: u8) -> BTreeSet<String> {
        let mut found = BTreeSet::new();
        for at in (0..text.len().saturating_sub(start.len())).filter(|at| text[*at..].starts_with(start)) {
            let rest = &text[at + start.len()..];
            let own = rest.iter().take(200).position(|byte| *byte == end).map(|n| &rest[..n]);
            let Some(own) = own.and_then(|own| std::str::from_utf8(own).ok()) else { continue };
            let is_place = own.rsplit_once(':').is_some_and(|(file, line)| {
                line.parse::<u32>().is_ok() && ["src/", "deps/"].iter().any(|top| file.starts_with(top))
            });
            if is_place {
                found.insert(own.to_string());
            }
        }
        found
    }

    /// spec 021 FR25: where a check of Node's fails, the program names the place as the release does, word for word. `tests/checks.txt` has those that the release doesn't have, and nobody has explained each of
    /// them: a compiler leaves a check out that it knows to hold.
    #[test]
    fn checks_name_their_places_as_the_release() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let versions = Versions::load(&root).unwrap();
        let Some(node) = versions.set("latest").unwrap().if_there("node").unwrap() else {
            eprintln!("not run: `node` has not been fetched");
            return;
        };
        let ours: BTreeSet<String> = files_below(&root.join(DIRECTORY))
            .unwrap()
            .iter()
            .flat_map(|(_, text)| places_of_checks(text, b"\"../", b'"'))
            .collect();
        let release = std::fs::read_dir(node.join("release")).unwrap().map(|entry| entry.unwrap().path());
        let program = release.map(|own| own.join("bin/node")).find(|path| path.is_file()).unwrap();
        let theirs = places_of_checks(&std::fs::read(program).unwrap(), b"../", 0);
        assert!(ours.len() > 2_000, "{}", ours.len());
        let others: Vec<&str> = ours.difference(&theirs).map(String::as_str).collect();
        let listed: Vec<&str> =
            include_str!("../tests/checks.txt").lines().filter(|line| !line.starts_with('#')).collect();
        assert_eq!(others, listed, "of {}", ours.len());
    }

    /// spec 021 FR25: what stops in the program is listed, with why, and the list has nothing else.
    #[test]
    fn what_stops_is_listed() {
        let stop = |of: &str, why: &str| (of.to_string(), why.to_string(), "regex:2751".to_string());
        let list = [("std::a", "x"), ("std::b", "y")];
        // One function can stop in several places.
        let all = [stop("std::a", "x"), stop("std::b", "y"), stop("std::a", "x")];
        assert!(hold(&all, &list).is_ok());
        for other in [stop("node::Start", "x"), stop("std::a", "y")] {
            let why = hold(&[all.to_vec(), vec![other.clone()]].concat(), &list).unwrap_err().to_string();
            assert!(why.starts_with("not read whole: ") && why.contains(&other.0), "{why}");
        }
        assert!(hold(&all[..1], &list).unwrap_err().to_string().ends_with("any more: std::b"));
    }

    /// spec 003 FR8: a check finds each file that is another one, one that is gone or left over, and that it was made from something else, without making anything.
    #[test]
    fn a_number_tells_what_is_another_one() {
        let place = std::env::temp_dir().join(format!("node-program-number-{}", std::process::id()));
        let mut files: Files = [("A.lean", "def a := 1\n"), ("places.txt", "src/a.cc: 1\n")]
            .map(|(n, t)| (n.into(), t.into()))
            .into();
        let made = hash_of(files.iter().map(|(name, text)| (name.as_str(), text.as_bytes())));
        files.insert(MADE_FROM.to_string(), says("1", &made));
        generated::write(&place, &files).unwrap();
        let what = |from: &str| -> Vec<&str> {
            let wrong = wrong(&place, from).unwrap();
            let of = |line: &String| if line.contains("something else") { "from" } else { "made" };
            wrong.iter().map(of).collect()
        };
        assert_eq!((what("1"), what("2")), (vec![], vec!["from"]));
        for (name, text) in [("A.lean", Some("def a := 2\n")), ("places.txt", None), ("B.lean", Some(""))] {
            match text {
                Some(text) => std::fs::write(place.join(name), text).unwrap(),
                None => std::fs::remove_file(place.join(name)).unwrap(),
            }
            assert_eq!((what("1"), what("2")), (vec!["made"], vec!["from", "made"]), "{name}");
            generated::write(&place, &files).unwrap();
            assert_eq!(what("1"), [""; 0]);
        }
        std::fs::remove_dir_all(&place).unwrap();
        assert_eq!(what("1"), ["from", "made"]);
    }
}
