//! `cargo xtask fetch`: the pinned upstream inputs (spec 003 FR7). Each version is brought into
//! `external/<input>/<version>/` and kept only if what arrived has the hash `external.toml` gives.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Read as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use anyhow::{Context as _, Result, bail, ensure};
use sha2::{Digest as _, Sha256};
use versions::{Latest, Version, VersionSet, Versions, stamp, stamp_path};

use crate::cli::{self, Args, Verdict};
use crate::pin::{self, Outside};
use crate::repo::{self, Repo};
use crate::stock::Toolchain;
use crate::tree::{Finding, Tree};
use crate::{generate, layout, own_comparisons, own_suites};
use crate::{whole, words};

pub fn fetch(repo: &Repo, args: &Args) -> Result<Verdict> {
    if args.flag("pin") {
        return pin::pin_all(repo, &args.positional);
    }
    let versions = Versions::load(&repo.root)?;
    let set = versions.set(args.value("versions").unwrap_or(versions::DEFAULT_SET))?;
    if let Some(from) = args.value("from") {
        let [name] = &args.positional[..] else { bail!("`--from` is for one input, by its name") };
        // As a shell would find it.
        return take(&versions, name, set.version(name)?, &std::env::current_dir()?.join(from));
    }
    if !args.flag("to-build") {
        for name in &args.positional {
            set.version(name)?;
        }
    }
    if args.flag("latest") {
        return latest(repo, &versions);
    }
    let mut names = args.positional.clone();
    // The libraries that somebody asks for. A text that only others are made from is none that has to be here.
    let mut asked: Option<Vec<String>> = None;
    if args.flag("to-build") {
        ensure!(args.value("sub-project").is_none(), "either `--to-build` or `--sub-project`");
        asked = Some(names.clone());
        names = generate::inputs_of(repo, &names)?.into_iter().collect();
    }
    if let Some(sub_project) = args.value("sub-project") {
        ensure!(names.is_empty(), "either inputs by name, or those of a sub-project");
        names = of_sub_project(repo, &versions, sub_project)?;
        let own = layout::libraries(&layout::folder(sub_project)).iter();
        let has_begun = |library: &&&str| repo.path(layout::source_directory(library)).join(library).is_dir();
        asked = Some(own.filter(has_begun).map(|library| library.to_string()).collect());
    }
    let has_names = args.flag("to-build") || args.value("sub-project").is_some();
    if let Some(asked) = asked {
        let needed = if asked.is_empty() { BTreeSet::new() } else { generate::inputs_of(repo, &asked)? };
        go_without(&versions, set, &mut names, &needed);
    }
    let inputs = match has_names && names.is_empty() {
        // No name stands for every input.
        true => Verdict::Pass,
        false => bring_set(repo, &versions, set, &names, args.flag("verify"))?,
    };
    let toolchain = match (args.positional.is_empty() || args.flag("to-build")) && !args.flag("verify") {
        true => start_toolchain(repo),
        false => Verdict::Pass,
    };
    Ok(Verdict::pass_if(inputs == Verdict::Pass && toolchain == Verdict::Pass))
}

/// Whether a version is not here, or only an older copy of it, and is for each person to get (`by-hand`).
fn is_for_a_person(versions: &Versions, name: &str, version: &str, pin: &Version) -> bool {
    pin.by_hand.is_some() && matches!(versions.if_there(name, version), Ok(None))
}

/// Take out of a list that nobody has written the texts that each person gets, that are not here, and that no library needs which somebody has
/// asked for; and say so.
fn go_without(versions: &Versions, set: VersionSet<'_>, names: &mut Vec<String>, needed: &BTreeSet<String>) {
    for (name, version, pin) in set.own() {
        if !needed.contains(name)
            && names.iter().any(|own| own == name)
            && is_for_a_person(versions, name, version, pin)
        {
            names.retain(|own| own != name);
            println!("{}", not_here(versions, name, version));
        }
    }
}

/// What is said of it: that it is not here, or that what is here is an old one, and where to get it.
fn not_here(versions: &Versions, name: &str, version: &str) -> String {
    versions.fetched(name, version).err().map_or(String::new(), |why| why.to_string())
}

/// Put a text in its place that nobody can fetch (`by-hand`), from a file that a person has got, or from a directory with such files. Its files
/// are known by their hashes.
fn take(versions: &Versions, name: &str, version: &str, from: &Path) -> Result<Verdict> {
    let (_, input) =
        versions.inputs().find(|(own, _)| *own == name).with_context(|| format!("no input `{name}`"))?;
    let pin = &input.versions[version];
    ensure!(
        pin.by_hand.is_some(),
        "`cargo xtask fetch {name}` brings it: `--from` is for a text with `by-hand`"
    );
    let ends: BTreeSet<Option<&std::ffi::OsStr>> =
        pin.files.keys().map(|file| Path::new(file).extension()).collect();
    let mut there: Vec<PathBuf> = match from.is_dir() {
        true => fs::read_dir(from)?.map(|entry| Ok(entry?.path())).collect::<Result<_>>()?,
        false => vec![from.to_path_buf()],
    };
    // Of a directory with everything that somebody has got, only what can be one of the files.
    let can_be = |path: &PathBuf| {
        ends.iter().any(|end| match (end, path.extension()) {
            (Some(end), Some(own)) => own.eq_ignore_ascii_case(end),
            (end, own) => end.is_none() && own.is_none(),
        })
    };
    there.retain(|path| !from.is_dir() || can_be(path));
    there.sort();
    let mut tried = Vec::new();
    let mut found: BTreeMap<&str, Vec<u8>> = BTreeMap::new();
    for path in there.iter().filter(|path| path.is_file()) {
        let bytes = match fs::read(path) {
            Ok(bytes) => bytes,
            Err(why) if from.is_dir() => {
                println!("{}: not looked at: {why}", path.display());
                continue;
            }
            Err(why) => return Err(why).with_context(|| format!("reading {}", path.display())),
        };
        for part in as_published(&bytes) {
            let hash = format!("sha256:{}", sha256(part));
            match pin.files.iter().find(|(_, pinned)| **pinned == hash) {
                Some((file, _)) => {
                    println!("{file}: {}", path.display());
                    found.insert(file, part.to_vec());
                }
                None => tried.push(format!("{}: {hash} of its first {} bytes", path.display(), part.len())),
            }
        }
    }
    let missing: Vec<&str> =
        pin.files.keys().map(String::as_str).filter(|file| !found.contains_key(file)).collect();
    if !missing.is_empty() {
        println!(
            "not in {}: {}; what is there has another hash than external.toml",
            from.display(),
            missing.join(", ")
        );
        // For whoever writes the entry.
        tried.iter().for_each(|line| println!("  {line}"));
        return Ok(Verdict::Fail);
    }
    let directory = versions.own_place(name, version);
    let work = directory.with_file_name(format!(".taking-{}", std::process::id()));
    fs::create_dir_all(&work).with_context(|| format!("creating {}", work.display()))?;
    let put = || -> Result<()> {
        for (file, bytes) in &found {
            fs::write(work.join(file), bytes).with_context(|| format!("writing {file}"))?;
        }
        let (hash, _) = tree_hash(&work)?;
        ensure!(
            hash == pin.hash,
            "{name} {version}: the files are those that are pinned, and external.toml needs `hash = \"{hash}\"`"
        );
        put_in_place(&work, &directory)
    };
    let done = put();
    let _ = fs::remove_dir_all(&work);
    done?;
    println!("{name} {version}: here, as pinned");
    Ok(Verdict::Pass)
}

/// A file as it is, and what it was before each update that was appended to it. A shop appends to a PDF whose copy it is, and leaves the
/// publisher's file as it was before that: up to an `%%EOF`, with or without an end of the line behind it (ISO 32000-1, 7.5.6).
fn as_published(bytes: &[u8]) -> Vec<&[u8]> {
    const END: &[u8] = b"%%EOF";
    let mut parts = vec![bytes];
    for at in
        bytes.windows(END.len()).enumerate().filter(|(_, own)| *own == END).map(|(at, _)| at + END.len())
    {
        let rest = &bytes[at..];
        let ends = [&b""[..], b"\n", b"\r", b"\r\n"].into_iter().filter(|end| rest.starts_with(end));
        parts.extend(ends.map(|end| &bytes[..at + end.len()]));
    }
    parts
}

/// Start the Lean that builds, which elan brings when it is not here: 300 MB, which come now and not when a check starts it many times
/// at once.
fn start_toolchain(repo: &Repo) -> Verdict {
    let start = |lean: Toolchain| {
        repo::output(lean.run(repo, &lean.program("lean")).arg("--stdin").stdin(std::process::Stdio::null()))
    };
    let started = Toolchain::pinned(repo).and_then(start);
    match &started {
        Ok(_) => println!("lean-toolchain: it starts"),
        Err(why) => println!("lean-toolchain: WRONG: {why:#}"),
    }
    Verdict::pass_if(started.is_ok())
}

/// The commands that every sub-project needs: what writes its Lean, and what checks it.
const FOR_ALL: [&str; 4] = ["gen", "axioms", "replay", "compare-builds"];

/// The inputs that a sub-project cannot be checked without: those of its suites and comparisons, of the examples of its README, and those that
/// every one needs.
fn of_sub_project(repo: &Repo, versions: &Versions, sub_project: &str) -> Result<Vec<String>> {
    ensure!(!layout::libraries(&layout::folder(sub_project)).is_empty(), "no sub-project `{sub_project}`");
    let own = ["conformance", "differential"].map(|command| format!("{command} {sub_project}/"));
    let readme = format!("readmes {sub_project}");
    let is_read = |line: &String| {
        FOR_ALL.contains(&line.as_str()) || *line == readme || own.iter().any(|own| line.starts_with(own))
    };
    let of_crates = of_crates(repo)?;
    let read = versions
        .inputs()
        .filter(|(name, input)| is_used(versions, &of_crates, name) && input.used_by.iter().any(is_read));
    Ok(read.map(|(name, _)| name.to_string()).collect())
}

/// Bring the inputs of a set, or with `verify` check the ones that are there: the named ones, or those
/// that some command reads. One that does not come, or is something else than was pinned, does not keep the others from coming.
pub fn bring_set(
    repo: &Repo,
    versions: &Versions,
    set: VersionSet<'_>,
    names: &[String],
    only_verify: bool,
) -> Result<Verdict> {
    let mut chosen = Vec::new();
    let mut unused = Vec::new();
    let mut for_people = Vec::new();
    let mut by_hand = Vec::new();
    let of_crates = of_crates(repo)?;
    // `words` reads every text, those too that otherwise only people read.
    let texts = if names.is_empty() { words::inputs(repo, versions)? } else { BTreeSet::new() };
    let is_for_people = |name: &str| {
        !texts.contains(name) && versions.inputs().any(|(n, input)| n == name && input.read_by.is_some())
    };
    for (name, version, pin) in set.picks() {
        if names.is_empty() && is_for_a_person(versions, name, version, pin) {
            by_hand.push(not_here(versions, name, version));
        } else if names.is_empty() && is_for_people(name) {
            for_people.push(name);
        } else if names.is_empty() && !is_used(versions, &of_crates, name) {
            unused.push(name);
        } else if names.is_empty() || names.iter().any(|n| n == name) {
            chosen.push((name, version, pin));
        }
    }
    let mut good = true;
    for (name, version, pin) in chosen {
        let mut directory = versions.directory(name, version);
        let kept_for = versions.inputs().find(|(n, _)| *n == name).and_then(|(_, i)| i.kept_for.as_deref());
        let state = if is_for_a_person(versions, name, version, pin) {
            State::Wrong(not_here(versions, name, version))
        } else if only_verify {
            verify(&directory, pin, kept_for)?
        } else if is_here(&directory, pin)? {
            State::Good("already here".to_string())
        } else {
            directory = versions.own_place(name, version);
            match bring(repo, &directory, pin) {
                Ok(()) => State::Good("fetched".to_string()),
                Err(why) if why.is::<NotThere>() && kept_for.is_some() => {
                    absent(&format!("{why:#}"), kept_for)
                }
                Err(why) => State::Wrong(format!("{why:#}")),
            }
        };
        // A text that is as pinned can still be a part of one.
        let input = versions.inputs().find(|(own, _)| *own == name).map(|(_, input)| input);
        let parts = match (&state, input) {
            (State::Good(_), Some(input)) => whole::check(input, pin, &directory)?,
            _ => Vec::new(),
        };
        for wrong in &parts {
            println!("{name} {version}: NOT WHOLE: {wrong}");
        }
        good &= !matches!(state, State::Wrong(_)) && parts.is_empty();
        match state {
            State::Good(state) | State::Gone(state) => println!("{name} {version}: {state}"),
            State::Wrong(wrong) => println!("{name} {version}: WRONG: {wrong}"),
        }
    }
    if !by_hand.is_empty() {
        println!("not here, and not for a program to fetch:\n  {}", by_hand.join("\n  "));
    }
    if !for_people.is_empty() {
        println!("not looked at, since they are for people to read: {}", for_people.join(", "));
    }
    if !unused.is_empty() {
        println!("not looked at, since no command reads them yet: {}", unused.join(", "));
    }
    Ok(Verdict::pass_if(good))
}

/// How an input stands.
#[derive(Debug, PartialEq, Eq)]
enum State {
    Good(String),
    /// It is not here, and that may be, for its server does not keep it. Whoever uses it says that it goes without.
    Gone(String),
    Wrong(String),
}

/// An input that is not here, and how long its server keeps it when that is not for good.
fn absent(why: &str, kept_for: Option<&str>) -> State {
    match kept_for {
        Some(time) => State::Gone(format!(
            "{why}; its server keeps a version for {time}, and when it is gone a newer one has to be pinned"
        )),
        None => State::Wrong(why.to_string()),
    }
}

/// The suites and the comparisons that the crates in `crates/` have, each with its command: `conformance wpt`.
pub fn of_crates(repo: &Repo) -> Result<BTreeSet<String>> {
    let mut tree = Tree::default();
    for entry in fs::read_dir(repo.path("crates")).into_iter().flatten() {
        let name = entry?.file_name().to_string_lossy().into_owned();
        let path = format!("crates/{name}/Cargo.toml");
        if let Ok(text) = fs::read_to_string(repo.path(&path)) {
            tree.files.insert(path, text);
        }
    }
    let suites = own_suites::all(&tree)?.into_iter().map(|own| format!("conformance {}", own.name));
    let comparisons =
        own_comparisons::all(&tree)?.into_iter().map(|own| format!("differential {}", own.name));
    Ok(suites.chain(comparisons).collect())
}

/// Whether a command that exists reads the input. A suite of the main project can be named that nobody has built yet, `conformance wpt`: it is there when a crate has it (`of_crates`).
pub fn is_used(versions: &Versions, of_crates: &BTreeSet<String>, name: &str) -> bool {
    let input = versions.inputs().find(|(n, _)| *n == name).map(|(_, input)| input);
    input.into_iter().flat_map(|i| &i.used_by).any(|line| {
        let argv: Vec<String> = line.split_whitespace().map(str::to_string).collect();
        let of = argv.get(1).filter(|name| !name.contains('/'));
        let is_of_a_crate = match argv.first().map(String::as_str) {
            Some("conformance") => of.is_some_and(|name| own_suites::is_name(name)),
            Some("differential") => of.is_some_and(|name| own_comparisons::is_name(name)),
            _ => false,
        };
        cli::parse(crate::COMMANDS, &argv).is_ok()
            && (!is_of_a_crate || of_crates.contains(&argv[..2].join(" ")))
    })
}

/// Whether the version is here, also when somebody has put it there by hand, on a machine that cannot fetch it. Then all of it is
/// read, once.
fn is_here(directory: &Path, pin: &Version) -> Result<bool> {
    if stamp(directory).is_some_and(|hash| hash == pin.hash) {
        return Ok(true);
    }
    let is_pinned = directory.is_dir() && tree_hash(directory)?.0 == pin.hash;
    if is_pinned {
        fs::write(stamp_path(directory), format!("{}\n", pin.hash)).context("writing the hash")?;
    }
    Ok(is_pinned)
}

/// Give another checkout the inputs that its commit pins, as links to the ones that are here. `fetch` brings
/// it the others, in their own place: the same version can have another hash on another commit, and what is
/// here must stay as this commit pins it. What lies beside that is given too (`versions::beside`), and what is a part of what is here is made there first (`make_a_part`). A link from an earlier commit goes where nothing here is as this one pins it: then it is not here,
/// which whoever reads it can say of it alone, and not here in another way, which is an error of the whole checkout.
pub fn lend(repo: &Repo, other: &Repo) -> Result<()> {
    let ours = Versions::load(&repo.root)?;
    let theirs = Versions::load(&other.root)?;
    for (name, input) in theirs.inputs() {
        for (version, pin) in &input.versions {
            let (from, to) = (ours.own_place(name, version), theirs.own_place(name, version));
            let is_pinned = |directory: &Path| stamp(directory).is_some_and(|hash| hash == pin.hash);
            let of_others = versions::beside(&ours.own_place(name, version), &pin.hash);
            // As somebody has called it until Jan 1 2027, `<version>-<hash>`: machines that count have such.
            let hash = pin.hash.trim_start_matches("sha256:");
            let as_before =
                of_others.parent().and_then(Path::parent).map(|all| all.join(format!("{version}-{hash}")));
            // What a link leads to can have been replaced since the hash was written beside the link.
            let leads_to = fs::read_link(&to).ok();
            let is_there = is_pinned(&to) && leads_to.as_deref().is_none_or(is_pinned);
            if is_there {
                continue;
            }
            // What an earlier commit had there goes: a link, or what `fetch` has brought for it, which goes beside it.
            if leads_to.is_some() {
                fs::remove_file(&to).with_context(|| format!("removing {}", to.display()))?;
                let _ = fs::remove_file(stamp_path(&to));
            } else {
                set_aside(&to)?;
            }
            let places: Vec<PathBuf> =
                [from.clone(), of_others.clone()].into_iter().chain(as_before).collect();
            let from = match places.into_iter().find(|from| is_pinned(from)) {
                Some(from) => from,
                None => {
                    let own = ours.inputs().find(|(own, _)| *own == name);
                    let own = own.and_then(|(_, input)| input.versions.get(version));
                    let is_made = own.is_some_and(|own| {
                        stamp(&from).is_some_and(|hash| hash == own.hash)
                            && make_a_part(&from, own, pin, &of_others).unwrap_or(false)
                    });
                    if !is_made {
                        continue;
                    }
                    of_others
                }
            };
            if to.exists() {
                fs::remove_dir_all(&to).with_context(|| format!("removing {}", to.display()))?;
            }
            fs::create_dir_all(to.parent().context("a version's directory has a parent")?)?;
            std::os::unix::fs::symlink(&from, &to).with_context(|| format!("linking {}", to.display()))?;
            fs::write(stamp_path(&to), format!("{}\n", pin.hash)).context("writing the hash")?;
        }
    }
    Ok(())
}

/// Make what a pin means of a tree that has more, where the tree's own pin says that it has all of it from the same place: a pin gets more files under the same version, and then every commit from before means a part of what is here. Whether it is that part is for its hash to say, and what is another one goes.
/// (On Jan 2 2027 a cycle searched 123 commits for the one that broke a check, and none of the 75 before the last change of ICU's pin could be tried.)
fn make_a_part(whole: &Path, own: &Version, pin: &Version, place: &Path) -> Result<bool> {
    static COUNT: AtomicUsize = AtomicUsize::new(0);
    let is_within = |path: &str, all: &[String]| {
        all.iter().any(|own| {
            path == own || path.strip_prefix(own.as_str()).is_some_and(|rest| rest.starts_with('/'))
        })
    };
    let is_same_commit = pin.git.is_none()
        || pin.git == own.git
            && pin.commit == own.commit
            && !pin.paths.is_empty()
            && (own.paths.is_empty() || pin.paths.iter().all(|path| is_within(path, &own.paths)));
    let has = |all: &BTreeMap<String, String>, some: &BTreeMap<String, String>| {
        some.iter().all(|(name, from)| all.get(name) == Some(from))
    };
    if pin.by_hand.is_some()
        || !is_same_commit
        || !has(&own.files, &pin.files)
        || !has(&own.archives, &pin.archives)
    {
        return Ok(false);
    }
    let named: Vec<String> =
        pin.paths.iter().chain(pin.files.keys()).chain(pin.archives.keys()).cloned().collect();
    // Others can make the same at this moment: it is there whole or not at all.
    let external = place.parent().and_then(Path::parent).context("a version's directory has a parent")?;
    let work =
        external.join(format!(".making-{}-{}", std::process::id(), COUNT.fetch_add(1, Ordering::Relaxed)));
    let made = || -> Result<bool> {
        for name in &named {
            link_all(&whole.join(name), &work.join(name))?;
        }
        if tree_hash(&work)?.0 != pin.hash {
            return Ok(false);
        }
        fs::create_dir_all(place.parent().context("a version's directory has a parent")?)?;
        // Who comes second finds it there.
        let _ = fs::rename(&work, place);
        fs::write(stamp_path(place), format!("{}\n", pin.hash)).context("writing the hash")?;
        Ok(place.is_dir())
    };
    let made = made();
    let _ = fs::remove_dir_all(&work);
    made
}

/// Have a file, or a directory with all that is in it, at another place too: the files are the same ones, and take no room.
fn link_all(from: &Path, to: &Path) -> Result<()> {
    let kind = fs::symlink_metadata(from).with_context(|| format!("reading {}", from.display()))?.file_type();
    if kind.is_dir() {
        fs::create_dir_all(to)?;
        for entry in fs::read_dir(from).with_context(|| format!("reading {}", from.display()))? {
            let entry = entry?;
            link_all(&entry.path(), &to.join(entry.file_name()))?;
        }
        return Ok(());
    }
    fs::create_dir_all(to.parent().context("a file is in a directory")?)?;
    if kind.is_symlink() {
        return std::os::unix::fs::symlink(fs::read_link(from)?, to)
            .with_context(|| format!("linking {}", to.display()));
    }
    fs::hard_link(from, to)
        .or_else(|_| fs::copy(from, to).map(|_| ()))
        .with_context(|| format!("linking {}", to.display()))
}

/// Whether what is on disk is what the pin says, without the network.
fn verify(directory: &Path, pin: &Version, kept_for: Option<&str>) -> Result<State> {
    if !directory.is_dir() {
        return Ok(absent("not fetched", kept_for));
    }
    let (hash, files) = tree_hash(directory)?;
    // Whoever reads it goes by the hash beside it, which can be older than the files.
    let is_known = stamp(directory).is_some_and(|known| known == pin.hash);
    if hash == pin.hash && !is_known {
        fs::write(stamp_path(directory), format!("{}\n", pin.hash)).context("writing the hash")?;
    }
    Ok(match hash == pin.hash {
        true => State::Good(format!("as pinned ({files} file{})", if files == 1 { "" } else { "s" })),
        false => State::Wrong(format!("its hash is {hash}, and external.toml says {}", pin.hash)),
    })
}

/// Nothing came, and not something else than was pinned.
#[derive(Debug)]
struct NotThere;

impl std::fmt::Display for NotThere {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("it cannot be downloaded")
    }
}

impl std::error::Error for NotThere {}

/// Bring a version, check its hash, and only then put it in place.
fn bring(repo: &Repo, directory: &Path, pin: &Version) -> Result<()> {
    let parent = directory.parent().context("a version's directory has a parent")?;
    let work = parent.join(format!(".fetching-{}", std::process::id()));
    let tree = work.join("tree");
    fs::create_dir_all(&tree).with_context(|| format!("creating {}", tree.display()))?;
    let result =
        download(repo, Some(&own(repo, directory)), &work, &tree, pin).context(NotThere).and_then(|()| {
            let (hash, files) = tree_hash(&tree)?;
            ensure!(hash == pin.hash, "{files} files with the hash {hash}; external.toml says {}", pin.hash);
            put_in_place(&tree, directory)
        });
    fs::remove_dir_all(&work).with_context(|| format!("removing {}", work.display()))?;
    result
}

/// The inputs that the repository has itself, as they are (DEC-11), each beside a notice that says whose it is.
const OWN: &str = "inputs";
const NOTICE: &str = "LICENSE.md";

/// Every version of an input that the repository has itself is the one that is pinned, file by file, and says whose it is.
pub fn check_own(repo: &Repo, tree: &Tree, versions: &Versions) -> Result<Vec<Finding>> {
    let mut findings = Vec::new();
    let mut there: BTreeMap<(&str, &str), Vec<&str>> = BTreeMap::new();
    for path in tree.files.keys().chain(&tree.binary) {
        match path.split('/').collect::<Vec<_>>()[..] {
            [OWN, input, version, file] => there.entry((input, version)).or_default().push(file),
            [OWN, ..] => {
                findings.push(Finding::new(
                    path,
                    0,
                    "is no `inputs/<input>/<version>/<file>` (spec 003 FR7)",
                ));
            }
            _ => {}
        }
    }
    for ((name, version), files) in there {
        let directory = format!("{OWN}/{name}/{version}");
        let input = versions.inputs().find(|(own, _)| *own == name).map(|(_, input)| input);
        let Some(pin) = input.and_then(|input| input.versions.get(version)) else {
            findings.push(Finding::new(&directory, 0, "is not in external.toml (spec 003 FR7)"));
            continue;
        };
        let notice = tree.files.get(&format!("{directory}/{NOTICE}"));
        if notice.is_none_or(|text| text.trim().is_empty()) {
            let message = "has no LICENSE.md that says whose it is and where it is from (spec 003 FR7)";
            findings.push(Finding::new(&directory, 0, message));
        }
        let mut lines = Vec::new();
        for file in files.into_iter().filter(|file| *file != NOTICE) {
            let path = repo.path(&directory).join(file);
            let content = fs::read(&path).with_context(|| format!("reading {}", path.display()))?;
            lines.push((file.to_string(), sha256(&content)));
        }
        let hash = hash_of(lines);
        if hash != pin.hash {
            let message =
                format!("is something else than external.toml pins: its hash is {hash} (spec 003 FR7)");
            findings.push(Finding::new(&directory, 0, message));
        }
    }
    Ok(findings)
}

/// Where the repository would have files of this version itself: `inputs/<input>/<version>/`.
fn own(repo: &Repo, directory: &Path) -> PathBuf {
    let names: Vec<_> = directory.components().rev().take(2).collect();
    names.iter().rev().fold(repo.path(OWN), |path, name| path.join(name))
}

/// Make what was brought the version's directory, with its hash beside it. Another tree that was brought there before goes beside it, for another commit still means that one (`versions::beside`).
pub fn put_in_place(tree: &Path, directory: &Path) -> Result<()> {
    set_aside(directory)?;
    if directory.exists() {
        fs::remove_dir_all(directory).with_context(|| format!("removing {}", directory.display()))?;
    }
    fs::create_dir_all(directory.parent().context("a version's directory has a parent")?)?;
    let (hash, _) = tree_hash(tree)?;
    fs::rename(tree, directory).with_context(|| format!("creating {}", directory.display()))?;
    fs::write(stamp_path(directory), format!("{hash}\n")).context("writing the hash")
}

/// Move a version's directory to where its tree is found by its hash, when it is still what came and nothing is there yet.
fn set_aside(directory: &Path) -> Result<()> {
    let Some(hash) = stamp(directory) else { return Ok(()) };
    let others = versions::beside(directory, &hash);
    if others.is_dir() || tree_hash(directory)?.0 != hash {
        return Ok(());
    }
    fs::create_dir_all(others.parent().context("a version's directory has a parent")?)?;
    fs::rename(directory, &others).with_context(|| format!("moving {}", directory.display()))?;
    fs::write(stamp_path(&others), format!("{hash}\n")).context("writing the hash")?;
    let _ = fs::remove_file(stamp_path(directory));
    Ok(())
}

/// The network, for `fetch --pin`.
pub struct Network<'a> {
    pub repo: &'a Repo,
    /// A directory for what git gets.
    pub work: PathBuf,
}

impl Outside for Network<'_> {
    fn page(&self, address: &str) -> Result<String> {
        Ok(text(&repo::bytes(curl(self.repo, &PATIENCE).arg(address))?))
    }

    fn head(&self, repository: &str, branch: Option<&str>) -> Result<Option<String>> {
        let line = repo::output(git(self.repo).args(["ls-remote", repository, &reference(branch)]))?;
        Ok(line.split_whitespace().next().map(str::to_string))
    }

    fn commit(&self, repository: &str, commit: &str) -> Result<(String, Vec<String>)> {
        if self.work.exists() {
            fs::remove_dir_all(&self.work).with_context(|| format!("removing {}", self.work.display()))?;
        }
        fs::create_dir_all(&self.work).with_context(|| format!("creating {}", self.work.display()))?;
        let run = |args: &[&str]| repo::output(git(self.repo).arg("--git-dir").arg(&self.work).args(args));
        run(&["init", "--quiet", "--bare"])?;
        run(&["fetch", "--quiet", "--depth=1", "--no-tags", "--filter=blob:none", repository, commit])?;
        let day = run(&["show", "--no-patch", "--date=format-local:%Y-%m-%d", "--format=%cd", commit])?;
        let files = run(&["ls-tree", "-r", "-z", "--name-only", commit])?;
        let files = files.split('\0').filter(|file| !file.is_empty()).map(str::to_string).collect();
        Ok((day.trim().to_string(), files))
    }

    fn commits(&self, repository: &str, path: &str) -> Result<Vec<(String, String)>> {
        let own = self.work.with_file_name("history");
        if own.exists() {
            fs::remove_dir_all(&own).with_context(|| format!("removing {}", own.display()))?;
        }
        fs::create_dir_all(&own).with_context(|| format!("creating {}", own.display()))?;
        let run = |args: &[&str]| repo::output(git(self.repo).arg("--git-dir").arg(&own).args(args));
        run(&["init", "--quiet", "--bare"])?;
        run(&["fetch", "--quiet", "--no-tags", "--filter=blob:none", "--depth=200", repository, "HEAD"])?;
        let of = ["log", "-30", "--date=format-local:%Y-%m-%d", "--format=%H %cd", "FETCH_HEAD", "--", path];
        let log = run(&of)?;
        Ok(log.lines().filter_map(|line| line.split_once(' ')).map(|(a, b)| (a.into(), b.into())).collect())
    }

    fn bring(&self, pin: &Version, to: &Path) -> Result<String> {
        let work = self.work.with_file_name("brought");
        fs::create_dir_all(&work).with_context(|| format!("creating {}", work.display()))?;
        download(self.repo, None, &work, to, pin)?;
        Ok(tree_hash(to)?.0)
    }
}

/// Bring what is pinned. A file that is in `own` is taken from there, and its address says where that is from; the hash is held to what is pinned as ever. Without
/// `own`, as for `fetch --pin`, everything comes from its address.
fn download(repo: &Repo, own: Option<&Path>, work: &Path, tree: &Path, pin: &Version) -> Result<()> {
    if let (Some(url), Some(commit)) = (&pin.git, &pin.commit) {
        checkout(repo, &work.join("git"), tree, url, commit, &pin.paths)?;
    }
    for (name, url) in &pin.files {
        match own.map(|own| own.join(name)).filter(|here| here.is_file()) {
            Some(here) => {
                fs::copy(&here, tree.join(name)).with_context(|| format!("copying {}", here.display()))?;
            }
            None => save(repo, url, &tree.join(name))?,
        }
    }
    for (name, url) in &pin.archives {
        let (archive, to) = (work.join("archive"), tree.join(name));
        save(repo, url, &archive)?;
        unpack(repo, &archive, &to).with_context(|| format!("unpacking {url}"))?;
    }
    Ok(())
}

/// Unpack an archive into a new directory. A zip is known by its first bytes, for its address can end in anything.
fn unpack(repo: &Repo, archive: &Path, to: &Path) -> Result<()> {
    fs::create_dir(to).with_context(|| format!("creating {}", to.display()))?;
    let mut file = fs::File::open(archive).with_context(|| format!("reading {}", archive.display()))?;
    let mut first = Vec::new();
    file.by_ref().take(4).read_to_end(&mut first)?;
    if first == b"PK\x03\x04" {
        zip::ZipArchive::new(file)?.extract(to)?;
    } else {
        repo::output(repo.command("tar").arg("-xf").arg(archive).arg("-C").arg(to))?;
    }
    Ok(())
}

/// One commit of a repository, or the named parts of it, without its history.
fn checkout(repo: &Repo, own: &Path, tree: &Path, url: &str, commit: &str, paths: &[String]) -> Result<()> {
    let run = |args: &[&str]| {
        let mut command = git(repo);
        // Nothing of the machine's own configuration may change what is checked out.
        command.args([
            "-c",
            "core.autocrlf=false",
            "-c",
            "core.symlinks=true",
            "-c",
            "advice.detachedHead=false",
        ]);
        repo::output(command.arg("--git-dir").arg(own).args(args))
    };
    run(&["init", "--quiet", "--bare"])?;
    run(&["remote", "add", "origin", url])?;
    // Of a part of a repository, only the files of that part: git gets them together when it writes
    // a sparse tree, and one at a time when it checks out paths.
    let filter: &[&str] = if paths.is_empty() { &[] } else { &["--filter=blob:none"] };
    if !paths.is_empty() {
        run(&["config", "core.sparseCheckout", "true"])?;
        let patterns: String = paths.iter().map(|path| format!("/{path}\n")).collect();
        fs::create_dir_all(own.join("info")).context("creating the repository's info directory")?;
        fs::write(own.join("info/sparse-checkout"), patterns).context("writing the paths")?;
    }
    let fetch = ["fetch", "--quiet", "--depth=1", "--no-tags"];
    run(&[&fetch[..], filter, &["origin", commit]].concat())?;
    let work_tree = format!("--work-tree={}", tree.to_str().context("the checkout's path is not UTF-8")?);
    run(&[&work_tree, "read-tree", "-m", "-u", commit])?;
    for path in paths {
        ensure!(tree.join(path).exists(), "the commit has no `{path}`");
    }
    Ok(())
}

/// How many seconds a server may take until it answers, and may then send nothing, and how often it is asked again.
struct Patience {
    until_it_answers: u32,
    without_a_byte: u32,
    again: u32,
}

const PATIENCE: Patience = Patience { until_it_answers: 30, without_a_byte: 60, again: 3 };

/// `curl`, which follows a page that has moved, fails when there is none, and does not wait forever.
fn curl(repo: &Repo, patience: &Patience) -> Command {
    let mut command = repo.command("curl");
    command.args(["--fail", "--silent", "--show-error", "--location"]);
    for (option, value) in [
        ("--connect-timeout", patience.until_it_answers),
        ("--speed-time", patience.without_a_byte),
        ("--retry", patience.again),
    ] {
        command.arg(option).arg(value.to_string());
    }
    command
}

/// `git` for what is elsewhere: it asks nobody for a name or a password, and gives up on a server that sends nothing for five
/// minutes, for one that packs a large repository can be silent for longer than one that sends a file.
fn git(repo: &Repo) -> Command {
    let mut command = repo.command("git");
    command.env("GIT_TERMINAL_PROMPT", "0");
    command.args(["-c", "http.lowSpeedLimit=1", "-c", "http.lowSpeedTime=300"]);
    command
}

fn save(repo: &Repo, url: &str, to: &Path) -> Result<()> {
    repo::output(curl(repo, &PATIENCE).args(["--proto", "=https", "--output"]).arg(to).arg(url))?;
    Ok(())
}

/// The SHA-256 of a directory and how many files it has: the hash of one line per file, sorted by
/// path, `<SHA-256 of the content>  <path>`; for a link, the content is `-> ` and its target.
pub fn tree_hash(directory: &Path) -> Result<(String, usize)> {
    let mut paths = Vec::new();
    let mut open = vec![directory.to_path_buf()];
    while let Some(next) = open.pop() {
        for entry in fs::read_dir(&next).with_context(|| format!("reading {}", next.display()))? {
            let entry = entry?;
            match entry.file_type()?.is_dir() {
                true => open.push(entry.path()),
                false => paths.push(entry.path()),
            }
        }
    }
    let line = |path: &PathBuf| -> Result<(String, String)> {
        let content = if path.symlink_metadata()?.is_symlink() {
            format!("-> {}", fs::read_link(path)?.display()).into_bytes()
        } else {
            fs::read(path).with_context(|| format!("reading {}", path.display()))?
        };
        let name = path.strip_prefix(directory)?.to_str().context("a path is not UTF-8")?;
        Ok((name.replace('\\', "/"), sha256(&content)))
    };
    // Each thread takes the next file: stock Lean has 18,724 of them with 3.3 GB, and is looked at by whatever has it judge.
    let next = AtomicUsize::new(0);
    let threads = processors::share().min(16).min(paths.len().max(1));
    let take = || -> Result<Vec<(String, String)>> {
        let mut lines = Vec::new();
        while let Some(path) = paths.get(next.fetch_add(1, Ordering::Relaxed)) {
            lines.push(line(path)?);
        }
        Ok(lines)
    };
    let lines = std::thread::scope(|scope| -> Result<Vec<(String, String)>> {
        let threads: Vec<_> = (0..threads).map(|_| scope.spawn(take)).collect();
        let mut lines = Vec::new();
        for thread in threads {
            lines.extend(thread.join().expect("no thread panicked")?);
        }
        Ok(lines)
    })?;
    let count = lines.len();
    Ok((hash_of(lines), count))
}

/// The hash of files, each by its path and the hash of its content.
fn hash_of(mut lines: Vec<(String, String)>) -> String {
    lines.sort();
    let mut all = Sha256::new();
    for (path, hash) in &lines {
        all.update(format!("{hash}  {path}\n"));
    }
    format!("sha256:{}", hex(&all.finalize()))
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// The SHA-256 of some bytes, in hexadecimal digits.
pub fn sha256(bytes: &[u8]) -> String {
    hex(&Sha256::digest(bytes))
}

/// Compare every default with the newest published version (spec 003 FR7).
fn latest(repo: &Repo, versions: &Versions) -> Result<Verdict> {
    let set = versions.set(versions::DEFAULT_SET)?;
    let mut found_so_far = Looked::default();
    for (name, input) in versions.inputs() {
        let pinned = set.version(name)?;
        if let Latest::Fixed { fixed } = &input.latest {
            println!("{name}: {pinned}; {fixed}");
            continue;
        }
        let newest = newest(repo, &input.latest);
        match (&input.latest, &input.versions[pinned].commit, &newest) {
            // Without releases, the default moves when a commit moves it, not every day.
            (Latest::Head { .. }, Some(commit), Ok(newest)) if commit != newest => {
                println!("{name}: {pinned}; it has no releases, and its newest commit is {newest}");
            }
            (Latest::Head { .. }, _, Ok(_)) => println!("{name}: {pinned}"),
            _ => println!("{}", found_so_far.row(name, pinned, newest)),
        }
    }
    for (name, (file, pin), (tags, tag)) in TOOLCHAINS {
        let text = fs::read_to_string(repo.path(file)).with_context(|| format!("reading {file}"))?;
        let pinned = found(&text, pin).with_context(|| format!("no version in {file}"))?;
        let source = Latest::Tags { tags: tags.to_string(), pattern: tag.to_string() };
        println!("{}", found_so_far.row(name, &pinned, newest(repo, &source)));
    }
    let Looked { behind, unknown } = found_so_far;
    println!("fetch: {behind} behind their latest published version, and {unknown} could not be looked up");
    Ok(Verdict::pass_if(found_so_far == Looked::default()))
}

/// How many inputs are behind their latest published version, and how many nobody knows it of.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Looked {
    behind: usize,
    unknown: usize,
}

impl Looked {
    /// What to say of an input, whose server may not have answered: the others are looked up all the same.
    fn row(&mut self, name: &str, pinned: &str, newest: Result<String>) -> String {
        match newest {
            Ok(newest) if order(pinned) < order(&newest) => {
                self.behind += 1;
                format!("{name}: {pinned}, newest is {newest}")
            }
            Ok(_) => format!("{name}: {pinned}"),
            Err(why) => {
                self.unknown += 1;
                format!("{name}: {pinned}, and its newest version could not be looked up: {why:#}")
            }
        }
    }
}

/// A file or a repository, and what a version looks like in it.
type Place = (&'static str, &'static str);

/// The toolchains (spec 003 FR3, FR5): where each is pinned, and where its releases are. slean has a release for each
/// version of Lean, and stock Lean is an input.
const TOOLCHAINS: [(&str, Place, Place); 2] = [
    (
        "slean",
        ("lean-toolchain", ":v{version}-slean.{version}\n"),
        ("https://github.com/vjeux/slean", "refs/tags/v{version}-slean.{version}\n"),
    ),
    (
        "Rust",
        ("rust-toolchain.toml", "channel = \"{version}\"\n"),
        ("https://github.com/rust-lang/rust", "refs/tags/{version}\n"),
    ),
];

/// The newest published version, or for an input without releases its newest commit.
fn newest(repo: &Repo, latest: &Latest) -> Result<String> {
    let (listing, pattern) = match latest {
        Latest::Fixed { .. } => bail!("it has only one"),
        Latest::Head { head, branch } => {
            let at = reference(branch.as_deref());
            let line = repo::output(git(repo).args(["ls-remote", head, &at]))?;
            return line.split_whitespace().next().map(str::to_string).with_context(|| format!("no {at}"));
        }
        Latest::Tags { tags, pattern } => {
            (repo::output(git(repo).args(["ls-remote", "--tags", "--refs", tags]))?, pattern)
        }
        Latest::Page { page, pattern } => (text(&repo::bytes(curl(repo, &PATIENCE).arg(page))?), pattern),
    };
    found(&listing, pattern).with_context(|| format!("nothing matches `{}`", pattern.trim_end()))
}

/// A page in some encoding that has the characters of ASCII. A version and what is around it are of those.
fn text(page: &[u8]) -> String {
    String::from_utf8_lossy(page).into_owned()
}

/// What a repository calls the newest commit of a branch, or without one of its main branch.
fn reference(branch: Option<&str>) -> String {
    branch.map_or("HEAD".to_string(), |name| format!("refs/heads/{name}"))
}

/// The greatest version that `pattern` finds in a listing. `{version}` in it stands for numbers
/// joined by `.` or `-`, with one more letter allowed (`2026f`); so `27.0.0-alpha.1` is not one. Where it stands twice, the
/// version is all from the first one to the end of the last.
pub fn found(listing: &str, pattern: &str) -> Option<String> {
    let parts: Vec<&str> = pattern.split("{version}").collect();
    let [before, between @ .., after] = &parts[..] else { return None };
    let candidates = listing.match_indices(before).filter_map(|(at, _)| {
        let text = &listing[at + before.len()..];
        let mut end = version_length(text)?;
        for part in between {
            let rest = text[end..].strip_prefix(part)?;
            end += part.len() + version_length(rest)?;
        }
        text[end..].starts_with(after).then_some(&text[..end])
    });
    candidates.max_by_key(|v| order(v)).map(str::to_string)
}

fn version_length(text: &str) -> Option<usize> {
    let bytes = text.as_bytes();
    let digits = |from: usize| bytes[from..].iter().take_while(|b| b.is_ascii_digit()).count();
    let mut end = digits(0);
    if end == 0 {
        return None;
    }
    while matches!(bytes.get(end), Some(b'.' | b'-')) && digits(end + 1) > 0 {
        end += 1 + digits(end + 1);
    }
    let letter = bytes.get(end).is_some_and(u8::is_ascii_lowercase)
        && !bytes.get(end + 1).is_some_and(u8::is_ascii_alphanumeric);
    Some(end + usize::from(letter))
}

/// What versions are compared by: their numbers, then the letter. Letters in front do not count,
/// as in `es2026`.
fn order(version: &str) -> (Vec<u64>, String) {
    let version = version.trim_start_matches(|c: char| !c.is_ascii_digit());
    let letter = version.trim_start_matches(|c: char| !c.is_ascii_alphabetic());
    let numbers = version.split(|c: char| !c.is_ascii_digit()).filter_map(|n| n.parse().ok());
    (numbers.collect(), letter.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::repo::Scratch;

    /// spec 003 FR7: the newest published version is found in each kind of listing; candidates and
    /// pre-releases are not published versions.
    #[test]
    fn newest_versions_are_found() {
        let tags = "aa\trefs/tags/es2025\nbb\trefs/tags/es2026\ncc\trefs/tags/es2026-errata\n\
            dd\trefs/tags/es2027-candidate-2027-03-31\n";
        assert_eq!(found(tags, "refs/tags/es{version}\n").as_deref(), Some("2026"));
        let node = r#"[{"version":"v27.0.0-alpha.0.5.0"},{"version":"v9.11.2"},{"version":"v26.15.1"}]"#;
        assert_eq!(found(node, "\"version\":\"v{version}\"").as_deref(), Some("26.15.1"));
        let drafts = r#"<a href="2025-12/">2025-12/</a> <a href="2026-06/">2026-06/</a>"#;
        assert_eq!(found(drafts, "\"{version}/\"").as_deref(), Some("2026-06"));
        let zones = "tzdata2026e.tar.gz\" tzdata2026f.tar.gz\" tzdata2026.tar.gz\"";
        assert_eq!(found(zones, "tzdata{version}.tar.gz\"").as_deref(), Some("2026f"));
        assert_eq!(found("nothing", "v{version}\n"), None);
        // slean's releases are for a version of Lean each: the newest is the newest one for the newest Lean.
        let (_, (_, pin), (_, tag)) = TOOLCHAINS[0];
        let slean: String =
            ["4.36.0-slean.1.28.0", "4.37.1-slean.1.9.0", "4.37.1-slean.1.27.0", "4.38.0-rc1-slean.1.28.0"]
                .map(|version| format!("aa\trefs/tags/v{version}\n"))
                .concat();
        assert_eq!(found(&slean, tag).as_deref(), Some("4.37.1-slean.1.27.0"));
        assert_eq!(found("vjeux/slean:v4.37.1-slean.1.27.0\n", pin).as_deref(), Some("4.37.1-slean.1.27.0"));
        assert!(order("4.37.1-slean.1.9.0") < order("4.37.1-slean.1.27.0"));
        assert!(order("4.37.1-slean.1.27.0") < order("4.38.0-slean.1.26.0"));
        assert_eq!(
            (reference(None).as_str(), reference(Some("gh-pages")).as_str()),
            ("HEAD", "refs/heads/gh-pages")
        );
        assert!(
            order("es2026") < order("2027")
                && order("1.9") < order("1.10")
                && order("8.4.6") == order("8.4.6")
        );
    }

    /// spec 003 FR7: a version is found on a page that is not in UTF-8, as the ITU's are, whose links to corrections go on after the
    /// name of a recommendation.
    #[test]
    fn pages_in_other_encodings_are_read() {
        let page = b"R\xe9vision <a href=\"T-REC-T.871-201105-I\"> <a href=\"T-REC-T.871-201303-I!Err1\">";
        assert_eq!(found(&text(page), "T-REC-T.871-{version}-I\"").as_deref(), Some("201105"));
    }

    /// spec 060 FR3, spec 003 FR7: with the inputs of a sub-project come those that every check of Lean needs, and none that
    /// only another part needs.
    #[test]
    fn a_sub_project_brings_what_its_checks_need() {
        let repo = Repo::find().unwrap();
        let versions = Versions::load(&repo.root).unwrap();
        let crypto = of_sub_project(&repo, &versions, "crypto").unwrap();
        for (input, expected) in [
            ("cavp", true),
            ("node", true),
            ("lean", true),
            ("ecma262", true),
            ("zlib", false),
            ("test262", false),
        ] {
            assert_eq!(crypto.iter().any(|name| name == input), expected, "{input}");
        }
    }

    /// spec 003 FR7, spec 060 FR3: an input that only a suite reads which no crate has yet is not brought, and nobody misses it.
    #[test]
    fn a_suite_that_nobody_has_built_reads_nothing() {
        let pin = |name: &str, used_by: &str| {
            format!(
                "[{name}]\ntitle = \"x\"\nused-by = [\"{used_by}\"]\nlatest = {{ fixed = \"it is one\" }}\n[{name}.versions.1]\nfiles = {{ a = \"https://x.org/a\" }}\n\
                 hash = \"sha256:{}\"\nlicense = \"MIT\"\n",
                "0".repeat(64)
            )
        };
        let external: String = [
            pin("a", "conformance wpt"),
            pin("b", "conformance crypto/cavp"),
            pin("c", "conformance nobody/none"),
            pin("d", "gen"),
            pin("e", "differential node"),
            pin("f", "conformance test262"),
            pin("g", "differential webgpu"),
        ]
        .concat();
        let versions = Versions::parse(
            Path::new(""),
            &external,
            "[latest]\na = \"1\"\nb = \"1\"\nc = \"1\"\nd = \"1\"\ne = \"1\"\nf = \"1\"\ng = \"1\"\n",
        )
        .unwrap();
        let manifest =
            |table: &str| format!("[package]\nname = \"x\"\n[package.metadata.{table}]\nrunner = \"r\"\n");
        let scratch = crate::repo::Scratch::new("used");
        let repo = &scratch.0;
        let read = || -> String {
            let of_crates = of_crates(repo).unwrap();
            versions
                .inputs()
                .map(|(name, _)| name)
                .filter(|name| is_used(&versions, &of_crates, name))
                .collect()
        };
        // Whether a sub-project has such a suite, its own crates and `files` say.
        assert_eq!(read(), "bdef");
        for (name, text) in [
            ("b", manifest("suites.wpt") + "subsystem = \"Web platform\"\n"),
            ("c", manifest("comparisons.webgpu")),
        ] {
            let place = repo.path("crates").join(name);
            fs::create_dir_all(&place).unwrap();
            fs::write(place.join("Cargo.toml"), text).unwrap();
        }
        assert_eq!(read(), "abdefg");
    }

    /// spec 003 FR7: the hash covers every path and every byte, and nothing else.
    #[test]
    fn tree_hash_covers_paths_and_contents() {
        let base = std::env::temp_dir().join(format!("lean-web-tree-{}", std::process::id()));
        let tree = |name: &str, files: &[(&str, &str)]| {
            let root = base.join(name);
            for (path, text) in files {
                let path = root.join(path);
                fs::create_dir_all(path.parent().unwrap()).unwrap();
                fs::write(path, text).unwrap();
            }
            tree_hash(&root).unwrap()
        };
        let one = tree("one", &[("a/b", "x"), ("c", "y")]);
        assert_eq!(one, tree("two", &[("c", "y"), ("a/b", "x")]));
        assert_ne!(one, tree("three", &[("a/b", "x"), ("c", "z")]));
        assert_ne!(one, tree("four", &[("a/b", "x"), ("d", "y")]));
        assert_eq!(one.1, 2);
        fs::remove_dir_all(&base).unwrap();
    }

    /// spec 003 FR7: only an input whose server does not keep it may be missing, and another one in its place is
    /// always wrong.
    #[test]
    fn only_what_is_not_kept_may_be_gone() {
        let base = std::env::temp_dir().join(format!("lean-web-gone-{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        let pin = Version {
            files: [("x".to_string(), "https://127.0.0.1:1/x".to_string())].into(),
            hash: format!("sha256:{}", "0".repeat(64)),
            license: "MIT".into(),
            ..Version::default()
        };
        let (directory, repo) = (base.join("v1"), Repo { root: base.clone() });
        let verify = |kept_for| verify(&directory, &pin, kept_for).unwrap();
        assert_eq!(verify(None), State::Wrong("not fetched".into()));
        assert!(matches!(verify(Some("a day")), State::Gone(why) if why.contains("for a day")));
        assert!(bring(&repo, &directory, &pin).unwrap_err().is::<NotThere>());
        fs::create_dir_all(&directory).unwrap();
        fs::write(directory.join("x"), "something else").unwrap();
        assert!(matches!(verify(Some("a day")), State::Wrong(_)));
        fs::remove_dir_all(&base).unwrap();
    }

    /// spec 003 FR7: files that are what is pinned can have an older hash beside them, by which their readers go. Whoever verifies them has read
    /// them, and writes the right one there; the hash beside other files stays as it is.
    #[test]
    fn an_old_hash_beside_the_right_files_is_corrected() {
        let base = std::env::temp_dir().join(format!("lean-web-old-hash-{}", std::process::id()));
        let directory = base.join("v1");
        fs::create_dir_all(&directory).unwrap();
        fs::write(directory.join("x"), "it").unwrap();
        let old = format!("sha256:{}", "0".repeat(64));
        let own = tree_hash(&directory).unwrap().0;
        for (pinned, beside) in [(&own, &own), (&old, &old)] {
            fs::write(stamp_path(&directory), "sha256:another").unwrap();
            let state =
                verify(&directory, &Version { hash: pinned.clone(), ..Version::default() }, None).unwrap();
            let is_it = pinned == &own;
            assert_eq!(matches!(state, State::Good(_)), is_it);
            assert_eq!(stamp(&directory).as_ref() == Some(beside), is_it);
        }
        fs::remove_dir_all(&base).unwrap();
    }

    /// spec 003 FR3, FR7: a version that somebody has put in its place is taken when it is the pinned one, and only then.
    #[test]
    fn what_was_put_there_by_hand_is_read() {
        let base = std::env::temp_dir().join(format!("lean-web-by-hand-{}", std::process::id()));
        let directory = base.join("v1");
        fs::create_dir_all(&directory).unwrap();
        fs::write(directory.join("x"), "it").unwrap();
        let hash = tree_hash(&directory).unwrap().0;
        let pin = |hash: &str| Version { hash: hash.to_string(), ..Version::default() };
        let other = format!("sha256:{}", "0".repeat(64));
        assert!(!is_here(&directory, &pin(&other)).unwrap() && stamp(&directory).is_none());
        assert!(
            is_here(&directory, &pin(&hash)).unwrap() && stamp(&directory).as_deref() == Some(hash.as_str())
        );
        assert!(
            !is_here(&directory, &pin(&other)).unwrap() && !is_here(&base.join("v2"), &pin(&hash)).unwrap()
        );
        fs::remove_dir_all(&base).unwrap();
    }

    /// spec 003 FR7, DEC-11: a file that the repository has itself is taken from there and not from its address, and only as it is pinned.
    #[test]
    fn a_file_of_the_repository_is_taken_from_there() {
        let base = std::env::temp_dir().join(format!("lean-web-own-file-{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        let repo = Repo { root: base.clone() };
        let own = base.join("inputs/list/1");
        fs::create_dir_all(&own).unwrap();
        fs::write(own.join("a.txt"), "it").unwrap();
        let hash = tree_hash(&own).unwrap().0;
        // What stands beside it is no part of the input.
        fs::write(own.join("LICENSE.md"), "whose it is").unwrap();
        let pin = |hash: &str, names: &[&str]| Version {
            // Nobody answers at this address.
            files: names.iter().map(|name| (name.to_string(), "https://127.0.0.1:1/".to_string())).collect(),
            hash: hash.to_string(),
            ..Version::default()
        };
        let there = base.join("external/list/1");
        bring(&repo, &there, &pin(&hash, &["a.txt"])).unwrap();
        assert_eq!(fs::read_to_string(there.join("a.txt")).unwrap(), "it");
        assert_eq!((stamp(&there), fs::read_dir(&there).unwrap().count()), (Some(hash.clone()), 1));
        let other = bring(&repo, &there, &pin(&format!("sha256:{}", "0".repeat(64)), &["a.txt"]));
        assert!(format!("{:#}", other.unwrap_err()).contains(&hash));
        assert_eq!(fs::read_to_string(there.join("a.txt")).unwrap(), "it");
        // What is only being pinned comes from its address: a file of that name in the directory that the command runs in, such as `LICENSE`, is another one.
        assert!(Path::new("Cargo.toml").is_file());
        let (work, to) = (base.join("work"), base.join("to"));
        fs::create_dir_all(&work).unwrap();
        fs::create_dir_all(&to).unwrap();
        assert!(download(&repo, None, &work, &to, &pin(&hash, &["Cargo.toml"])).is_err());
        assert!(!to.join("Cargo.toml").exists());
        fs::remove_dir_all(&base).unwrap();
    }

    /// spec 003 FR7, DEC-11: what the repository has of an input is what is pinned, no file more or less, and somebody says whose it is.
    #[test]
    fn what_the_repository_has_is_as_it_is_pinned() {
        let base = std::env::temp_dir().join(format!("lean-web-own-inputs-{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        let repo = Repo { root: base.clone() };
        let hash = hash_of(vec![("a.txt".to_string(), sha256(b"it"))]);
        let external = format!(
            "[list]\ntitle = \"x\"\nused-by = [\"gen\"]\nlatest = {{ fixed = \"it is one\" }}\n[list.versions.1]\n\
             files = {{ \"a.txt\" = \"https://example.com/a\" }}\nhash = \"{hash}\"\nlicense = \"x\"\n"
        );
        let versions = Versions::parse(&base, &external, "[latest]\nlist = \"1\"\n").unwrap();
        let found = |files: &[(&str, &str)]| {
            for (path, text) in files {
                let path = base.join(path);
                fs::create_dir_all(path.parent().unwrap()).unwrap();
                fs::write(path, text).unwrap();
            }
            let findings = check_own(&repo, &Tree::of(files), &versions).unwrap();
            findings.into_iter().map(|finding| finding.message).collect::<Vec<_>>().join("; ")
        };
        let notice = ("inputs/list/1/LICENSE.md", "somebody's");
        let file = ("inputs/list/1/a.txt", "it");
        assert_eq!(found(&[notice, file, ("lean/A.lean", "")]), "");
        assert!(
            found(&[file]).contains("LICENSE.md") && found(&[file, (notice.0, " ")]).contains("LICENSE.md")
        );
        for wrong in
            [&[notice][..], &[notice, (file.0, "other")], &[notice, file, ("inputs/list/1/b.txt", "")]]
        {
            assert!(found(wrong).contains("something else than external.toml pins"), "{wrong:?}");
        }
        assert!(found(&[("inputs/list/2/a.txt", "it")]).contains("not in external.toml"));
        assert!(found(&[("inputs/a.txt", "it")]).contains("inputs/<input>/<version>/<file>"));
        // Those of this project are.
        let repo = Repo::find().unwrap();
        let findings = check_own(&repo, &Tree::load(&repo).unwrap(), &Versions::load(&repo.root).unwrap());
        assert!(findings.unwrap().is_empty());
        fs::remove_dir_all(&base).unwrap();
    }

    /// spec 003 FR7: a text that each person gets is taken from their copy. What a shop has appended to the publisher's file, such as the name
    /// of its buyer, stays outside, whatever is behind the mark at the end; another file is refused, and so is a second look at the network.
    #[test]
    fn a_copy_of_ones_own_is_taken() {
        let published = b"%PDF-2.0 one %%EOF two\n%%EOF".to_vec();
        for end in ["", "\n", "\r\n"] {
            let whole =
                [&published[..], end.as_bytes(), b"3 0 obj (Licensed to somebody) endobj\n%%EOF\n"].concat();
            let parts = as_published(&whole);
            assert!(parts.contains(&&published[..]) && parts.contains(&&whole[..]), "{end:?}");
            assert!(parts.contains(&&whole[..published.len() + end.len()]));
        }

        let base = std::env::temp_dir().join(format!("lean-web-own-copy-{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(base.join("copies")).unwrap();
        let file = |name: &str, bytes: &[u8]| fs::write(base.join("copies").join(name), bytes).unwrap();
        file("mine.pdf", &[&published[..], b"\nSomebody's %%EOF\n"].concat());
        file("other.pdf", b"%PDF-2.0 another one %%EOF");
        file("notes.txt", &published);
        let expected = base.join("expected");
        fs::create_dir_all(&expected).unwrap();
        fs::write(expected.join("spec.pdf"), &published).unwrap();
        let hash = tree_hash(&expected).unwrap().0;
        let versions = |hash: &str| {
            let external = format!(
                "[spec]\ntitle = \"x\"\nused-by = [\"gen\"]\nlatest = {{ fixed = \"it is one\" }}\n[spec.versions.1]\n\
                 by-hand = \"https://example.com/shop\"\nfiles = {{ \"spec.pdf\" = \"sha256:{}\" }}\nhash = \"{hash}\"\nlicense = \"x\"\n",
                sha256(&published)
            );
            Versions::parse(&base, &external, "[latest]\nspec = \"1\"\n").unwrap()
        };
        let there = versions(&hash).directory("spec", "1");
        // While it is not here, a list that nobody has written goes without it, but for the library that somebody asks for.
        let repo = Repo { root: base.clone() };
        let left = |needed: &[&str]| {
            let (versions, mut names) = (versions(&hash), vec!["spec".to_string()]);
            let needed = needed.iter().map(|name| name.to_string()).collect();
            go_without(&versions, versions.set("latest").unwrap(), &mut names, &needed);
            names
        };
        let bring = |only_verify: bool| {
            let versions = versions(&hash);
            bring_set(&repo, &versions, versions.set("latest").unwrap(), &["spec".to_string()], only_verify)
                .unwrap()
        };
        assert_eq!((left(&[]), left(&["spec"])), (vec![], vec!["spec".to_string()]));
        assert_eq!((bring(false), bring(true)), (Verdict::Fail, Verdict::Fail));
        let from = |name: &str| take(&versions(&hash), "spec", "1", &base.join("copies").join(name));
        assert_eq!(from("other.pdf").unwrap(), Verdict::Fail);
        // By its name nobody can say that a file is none of them.
        assert_eq!(from("notes.txt").unwrap(), Verdict::Pass);
        fs::remove_dir_all(there.parent().unwrap()).unwrap();
        fs::remove_file(base.join("copies/mine.pdf")).unwrap();
        assert_eq!(from("").unwrap(), Verdict::Fail);
        file("mine.pdf", &[&published[..], b"\nSomebody's %%EOF\n"].concat());
        assert!(!there.exists());
        let wrong = take(&versions(&format!("sha256:{}", "0".repeat(64))), "spec", "1", &base.join("copies"));
        assert!(wrong.unwrap_err().to_string().contains(&hash) && !there.exists());
        for name in ["mine.pdf", ""] {
            assert_eq!(from(name).unwrap(), Verdict::Pass, "{name}");
            assert_eq!(fs::read(there.join("spec.pdf")).unwrap(), published);
            assert!(is_here(&there, versions(&hash).set("latest").unwrap().own().next().unwrap().2).unwrap());
            assert_eq!(fs::read_dir(there.parent().unwrap()).unwrap().count(), 2);
            assert_eq!(
                (left(&[]), bring(false), bring(true)),
                (vec!["spec".to_string()], Verdict::Pass, Verdict::Pass)
            );
            fs::remove_dir_all(there.parent().unwrap()).unwrap();
        }
        fs::remove_dir_all(&base).unwrap();
    }

    /// spec 003 FR7: an archive is unpacked by what it is, whatever its address ends in: the ITU's zips have none of that name.
    #[test]
    fn archives_are_known_by_their_bytes() {
        let base = std::env::temp_dir().join(format!("lean-web-archives-{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(base.join("in/a")).unwrap();
        fs::write(base.join("in/a/one.txt"), "it").unwrap();
        // One file `a/one.txt` with the content `it`, not compressed.
        let name = b"a/one.txt";
        let sum = !b"it".iter().fold(!0_u32, |sum, byte| {
            (0..8).fold(sum ^ u32::from(*byte), |sum, _| sum >> 1 ^ 0xEDB8_8320 & (sum & 1).wrapping_neg())
        });
        let sizes = [&sum.to_le_bytes()[..], &[2, 0, 0, 0], &[2, 0, 0, 0], &[9, 0]].concat();
        let own =
            [b"PK\x03\x04", &[20, 0, 0, 0, 0, 0, 0, 0, 0x21, 0][..], &sizes, &[0, 0], name, b"it"].concat();
        let entry =
            [b"PK\x01\x02", &[20, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0x21, 0][..], &sizes, &[0; 16][..], name]
                .concat();
        let end = [
            b"PK\x05\x06",
            &[0, 0, 0, 0, 1, 0, 1, 0][..],
            &u32::try_from(entry.len()).unwrap().to_le_bytes(),
            &u32::try_from(own.len()).unwrap().to_le_bytes(),
            &[0, 0],
        ]
        .concat();
        fs::write(base.join("zip"), [own, entry, end].concat()).unwrap();
        let repo = Repo { root: base.clone() };
        repo::output(repo.command("tar").args(["-czf", "tar", "-C", "in", "a"])).unwrap();
        for archive in ["zip", "tar"] {
            let to = base.join(format!("from-{archive}"));
            unpack(&repo, &base.join(archive), &to).unwrap();
            assert_eq!(fs::read_to_string(to.join("a/one.txt")).unwrap(), "it", "{archive}");
        }
        fs::remove_dir_all(&base).unwrap();
    }

    /// spec 003 FR7: an input that does not come, or is not what was pinned, keeps no other one from coming, and `fetch` fails.
    #[test]
    fn one_input_keeps_no_other_from_coming() {
        let repo =
            Repo { root: std::env::temp_dir().join(format!("lean-web-others-{}", std::process::id())) };
        let _ = fs::remove_dir_all(&repo.root);
        let external: String = ["a", "b", "c"]
            .iter()
            .map(|name| {
                format!(
                    "[{name}]\ntitle = \"x\"\nused-by = [\"gen\"]\nlatest = {{ fixed = \"it is one\" }}\n\
                     [{name}.versions.1]\nfiles = {{ x = \"https://127.0.0.1:1/x\" }}\n\
                     hash = \"sha256:{}\"\nlicense = \"MIT\"\n",
                    "0".repeat(64)
                )
            })
            .collect();
        let sets = "[latest]\na = \"1\"\nb = \"1\"\nc = \"1\"\n";
        let versions = Versions::parse(&repo.root, &external, sets).unwrap();
        // Which of them are texts.
        fs::create_dir_all(repo.path("xtask")).unwrap();
        fs::write(repo.path("xtask/words.toml"), "[licenses]\nMIT = \"yes: it says so\"\n[texts]\n[turns]\n")
            .unwrap();
        fs::write(repo.path("xtask/coverage.toml"), "[texts]\n[no-text]\n[left-out]\n[not-pinned]\n")
            .unwrap();
        // The last one is there already, so it is good whatever the others are.
        let there = versions.directory("c", "1");
        fs::create_dir_all(&there).unwrap();
        fs::write(stamp_path(&there), format!("sha256:{}\n", "0".repeat(64))).unwrap();
        let bring = |names: &[&str]| {
            let names: Vec<String> = names.iter().map(|name| name.to_string()).collect();
            bring_set(&repo, &versions, versions.set("latest").unwrap(), &names, false).unwrap()
        };
        assert_eq!(
            (bring(&["c"]), bring(&["a", "c"]), bring(&[])),
            (Verdict::Pass, Verdict::Fail, Verdict::Fail)
        );
        fs::remove_dir_all(&repo.root).unwrap();
    }

    /// spec 003 FR7: `fetch --pin` asks a repository for its newest commit, that commit's day and its files, and takes some of them.
    #[test]
    fn a_repository_says_what_is_new() {
        let theirs = crate::repo::Scratch::new("theirs");
        fs::create_dir_all(theirs.0.path("spec")).unwrap();
        let commit = theirs.commit(&[("LICENSE", Some("MIT")), ("spec/index.html", Some("one"))], "one");
        let head = theirs.git(&["rev-parse", &commit]).trim().to_string();
        let day = theirs.git(&["show", "--no-patch", "--date=format-local:%Y-%m-%d", "--format=%cd"]);
        // A server lets one ask for a commit; of a directory, one has to allow it.
        theirs.git(&["config", "uploadpack.allowAnySHA1InWant", "true"]);
        theirs.git(&["config", "uploadpack.allowFilter", "true"]);
        let url = format!("file://{}", theirs.0.root.display());
        let base = std::env::temp_dir().join(format!("lean-web-network-{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        let network = Network { repo: &theirs.0, work: base.join("git") };
        assert_eq!(network.head(&url, None).unwrap().as_deref(), Some(head.as_str()));
        assert_eq!(network.head(&url, Some("gh-pages")).unwrap(), None);
        for _ in 0..2 {
            let (at, files) = network.commit(&url, &head).unwrap();
            assert_eq!(
                (at.as_str(), &files[..]),
                (day.trim(), &["LICENSE".into(), "spec/index.html".into()][..])
            );
        }
        let more = theirs.commit(&[("spec/index.html", Some("two"))], "two");
        theirs.commit(&[("LICENSE", Some("MIT, again"))], "three");
        let of_page: Vec<String> =
            network.commits(&url, "spec/index.html").unwrap().into_iter().map(|(commit, _)| commit).collect();
        assert_eq!(of_page, [theirs.git(&["rev-parse", &more]).trim(), &head]);
        let pin = Version {
            git: Some(url),
            commit: Some(head),
            paths: vec!["spec/index.html".into()],
            ..Version::default()
        };
        let tree = base.join("tree");
        fs::create_dir_all(&tree).unwrap();
        let hash = network.bring(&pin, &tree).unwrap();
        assert_eq!(tree_hash(&tree).unwrap(), (hash.clone(), 1));
        let place = base.join("external/x/1");
        put_in_place(&tree, &place).unwrap();
        assert_eq!(stamp(&place), Some(hash.clone()));
        // The same version with more files: the one from before goes beside it, as long as it is still what came, and nothing else does.
        let bring = |files: &[(&str, &str)]| {
            fs::create_dir_all(&tree).unwrap();
            files.iter().for_each(|(name, text)| fs::write(tree.join(name), text).unwrap());
            put_in_place(&tree, &place).unwrap();
            stamp(&place).unwrap()
        };
        let more = bring(&[("a", "1"), ("b", "2")]);
        let old = versions::beside(&place, &hash);
        assert_eq!((stamp(&old), tree_hash(&old).unwrap().0), (Some(hash.clone()), hash.clone()));
        fs::write(place.join("a"), "somebody has changed it").unwrap();
        let again = bring(&[("c", "3")]);
        assert!(again != more && !versions::beside(&place, &more).exists() && old.is_dir());
        fs::remove_dir_all(&base).unwrap();
    }

    /// spec 003 FR7: what is behind is told, and so is what cannot be looked up: neither passes.
    #[test]
    fn what_cannot_be_looked_up_is_told() {
        let mut looked = Looked::default();
        assert_eq!(looked.row("a", "1.9", Ok("1.9".into())), "a: 1.9");
        assert_eq!(looked, Looked::default());
        assert_eq!(looked.row("a", "1.9", Ok("1.10".into())), "a: 1.9, newest is 1.10");
        assert!(
            looked
                .row("b", "1", Err(anyhow::anyhow!("no answer")))
                .ends_with("could not be looked up: no answer")
        );
        assert_eq!(looked, Looked { behind: 1, unknown: 1 });
    }

    /// spec 003 FR7: a server that takes the connection and says nothing is given up, and so is one that stops in the middle.
    #[test]
    fn a_silent_server_is_given_up() {
        use std::io::Write as _;
        use std::net::TcpListener;
        let repo = Repo { root: std::env::temp_dir() };
        let short = Patience { until_it_answers: 1, without_a_byte: 1, again: 0 };
        let ask = |url: String| {
            let out = curl(&repo, &short).args(["--noproxy", "*"]).arg(url).output().unwrap();
            (out.status.code(), String::from_utf8(out.stdout).unwrap())
        };
        const TIMEOUT: Option<i32> = Some(28);
        // Nobody takes this connection from the system, which has made it.
        let silent = TcpListener::bind("127.0.0.1:0").unwrap();
        assert_eq!(ask(format!("https://{}/x", silent.local_addr().unwrap())), (TIMEOUT, String::new()));
        let stops = TcpListener::bind("127.0.0.1:0").unwrap();
        let url = format!("http://{}/x", stops.local_addr().unwrap());
        // It answers whoever asks, and is there until the test is over.
        std::thread::spawn(move || {
            for stream in stops.incoming() {
                let mut stream = stream.unwrap();
                let _ = stream.write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 9\r\n\r\nabc");
                // Until the other side has gone.
                let _ = std::io::copy(&mut stream, &mut std::io::sink());
            }
        });
        // On a busy machine this server can be late itself; then nothing came before it was given up.
        let mut said = ask(url.clone());
        for _ in 0..20 {
            if !said.1.is_empty() {
                break;
            }
            assert_eq!(said.0, TIMEOUT);
            said = ask(url.clone());
        }
        assert_eq!(said, (TIMEOUT, "abc".to_string()));
        let written: Vec<_> = curl(&repo, &PATIENCE).get_args().map(|arg| arg.to_os_string()).collect();
        assert!(
            ["--connect-timeout", "30", "--speed-time", "60"]
                .iter()
                .all(|arg| written.contains(&(*arg).into()))
        );
    }

    /// spec 004 FR10: a commit from before a pin had all its files finds the part that it means, made of what is here; one that means a file from elsewhere, or one that has changed, finds nothing, and nothing stays of the attempt.
    #[test]
    fn what_an_older_commit_pins_is_made_of_what_is_here() {
        let scratch = Scratch::new("parts");
        let (ours, theirs) = (Repo { root: scratch.0.path("ours") }, Repo { root: scratch.0.path("theirs") });
        let whole = ours.path("external/icu/v1");
        for (path, text) in [
            ("LICENSE", "a"),
            ("source/common/one.cpp", "b"),
            ("source/common/two.cpp", "c"),
            ("source/commons", "d"),
        ] {
            fs::create_dir_all(whole.join(path).parent().unwrap()).unwrap();
            fs::write(whole.join(path), text).unwrap();
        }
        std::os::unix::fs::symlink("one.cpp", whole.join("source/common/link")).unwrap();
        // What it says of a tree with these of its paths.
        let hash_of_parts = |paths: &[&str]| {
            let place = scratch.0.path("part");
            let _ = fs::remove_dir_all(&place);
            paths.iter().for_each(|path| link_all(&whole.join(path), &place.join(path)).unwrap());
            tree_hash(&place).unwrap().0
        };
        let pin = |repo: &Repo, commit: &str, paths: &[&str], hash: &str| {
            let paths: Vec<String> = paths.iter().map(|path| format!("\"{path}\"")).collect();
            let external = format!(
                "[icu]\ntitle = \"x\"\nused-by = [\"gen\"]\nlatest = {{ fixed = \"one\" }}\n[icu.versions.v1]\ngit = \"https://example.com/icu\"\ncommit = \"{commit}\"\npaths = [{}]\nhash = \"{hash}\"\nlicense = \"MIT\"\n",
                paths.join(", ")
            );
            fs::create_dir_all(&repo.root).unwrap();
            fs::write(repo.path("external.toml"), external).unwrap();
            fs::write(repo.path("versions.toml"), "latest = { icu = \"v1\" }\n").unwrap();
        };
        let (new, old) = ("1".repeat(40), "2".repeat(40));
        let all = ["LICENSE", "source/common", "source/commons"];
        pin(&ours, &new, &all, &hash_of_parts(&all));
        fs::write(stamp_path(&whole), hash_of_parts(&all)).unwrap();
        let before = ["LICENSE", "source/common/one.cpp", "source/common/link"];
        let hash = hash_of_parts(&before);
        let others = || fs::read_dir(ours.path("external/.others/icu")).map_or(0, |all| all.count());
        // From another commit, with another hash, and with a file that is not here.
        for (commit, paths, hash) in [
            (&old, &before[..], &hash),
            (&new, &before, &format!("sha256:{}", "0".repeat(64))),
            (&new, &["LICENSE", "other"], &hash),
        ] {
            pin(&theirs, commit, paths, hash);
            lend(&ours, &theirs).unwrap();
            assert!(!theirs.path("external/icu/v1").exists(), "{paths:?}");
        }
        assert_eq!(others(), 0);
        pin(&theirs, &new, &before, &hash);
        lend(&ours, &theirs).unwrap();
        let made = theirs.path("external/icu/v1");
        assert_eq!(
            (stamp(&made), tree_hash(&made.canonicalize().unwrap()).unwrap().0),
            (Some(hash.clone()), hash)
        );
        assert!(!made.join("source/common/two.cpp").exists() && made.join("source/common/one.cpp").is_file());
        assert_eq!((others(), tree_hash(&whole).unwrap().0), (1, hash_of_parts(&all)));
    }

    /// spec 003 FR7, spec 004 FR10: another checkout gets links to the inputs that its commit pins. When it pins
    /// other files for the same version, it gets none, and what `fetch` puts there does not reach ours.
    #[test]
    fn lent_inputs_stay_as_they_are() {
        let base = std::env::temp_dir().join(format!("lean-web-lend-{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        let hash = |digit: &str| format!("sha256:{}", digit.repeat(64));
        let checkout = |name: &str, pins: [&str; 2]| {
            let repo = Repo { root: base.join(name) };
            fs::create_dir_all(&repo.root).unwrap();
            let input = |name: &str, digit: &str| {
                format!(
                    "[{name}]\ntitle = \"x\"\nused-by = [\"gen\"]\n\
                     latest = {{ tags = \"https://example.com/x\", pattern = \"v{{version}}\" }}\n\
                     [{name}.versions.v1]\nfiles = {{ x = \"https://example.com/x\" }}\n\
                     hash = \"{}\"\nlicense = \"MIT\"\n",
                    hash(digit)
                )
            };
            fs::write(repo.path("external.toml"), input("same", pins[0]) + &input("other", pins[1])).unwrap();
            fs::write(repo.path("versions.toml"), "latest = { same = \"v1\", other = \"v1\" }\n").unwrap();
            repo
        };
        let bring = |repo: &Repo, name: &str, digit: &str| {
            let directory = repo.path("external").join(name).join("v1");
            let _ = fs::remove_dir_all(&directory);
            fs::create_dir_all(&directory).unwrap();
            fs::write(directory.join("x"), digit).unwrap();
            fs::write(stamp_path(&directory), hash(digit)).unwrap();
        };
        let read = |repo: &Repo, name: &str| {
            let directory = repo.path("external").join(name).join("v1");
            (fs::read_to_string(directory.join("x")).ok(), stamp(&directory))
        };
        let (ours, theirs) = (checkout("ours", ["1", "2"]), checkout("theirs", ["1", "3"]));
        bring(&ours, "same", "1");
        bring(&ours, "other", "2");
        lend(&ours, &theirs).unwrap();
        assert_eq!(read(&theirs, "same"), (Some("1".into()), Some(hash("1"))));
        assert_eq!(read(&theirs, "other"), (None, None));
        // Unless somebody has put these files beside the ones that are pinned here.
        let beside = versions::beside(&ours.path("external/other/v1"), &hash("3"));
        fs::create_dir_all(&beside).unwrap();
        fs::write(beside.join("x"), "3").unwrap();
        lend(&ours, &theirs).unwrap();
        assert_eq!(read(&theirs, "other"), (None, None));
        fs::write(stamp_path(&beside), hash("3")).unwrap();
        lend(&ours, &theirs).unwrap();
        assert_eq!(read(&theirs, "other"), (Some("3".into()), Some(hash("3"))));
        assert_eq!(read(&ours, "other"), (Some("2".into()), Some(hash("2"))));
        // As such trees were called first.
        let before = ours.path("external/.others/other").join(format!("v1-{}", "6".repeat(64)));
        fs::create_dir_all(&before).unwrap();
        fs::write(before.join("x"), "6").unwrap();
        fs::write(stamp_path(&before), hash("6")).unwrap();
        checkout("theirs", ["1", "6"]);
        lend(&ours, &theirs).unwrap();
        assert_eq!(read(&theirs, "other"), (Some("6".into()), Some(hash("6"))));

        // A commit that pins what nobody here has: a link from before would be an error of the whole checkout, and what it leads to another tree under the old hash.
        checkout("theirs", ["1", "4"]);
        lend(&ours, &theirs).unwrap();
        assert_eq!(read(&theirs, "other"), (None, None));
        assert_eq!(
            (read(&theirs, "same"), read(&ours, "other")),
            ((Some("1".into()), Some(hash("1"))), (Some("2".into()), Some(hash("2"))))
        );
        checkout("theirs", ["1", "2"]);
        lend(&ours, &theirs).unwrap();
        assert_eq!(read(&theirs, "other"), (Some("2".into()), Some(hash("2"))));
        bring(&ours, "other", "5");
        lend(&ours, &theirs).unwrap();
        assert_eq!(read(&theirs, "other"), (None, None));
        bring(&ours, "other", "2");
        checkout("theirs", ["1", "3"]);
        lend(&ours, &theirs).unwrap();

        // The commit's own is brought in the place of what is not pinned, a link or not.
        bring(&theirs, "other", "3");
        bring(&theirs, "same", "4");
        assert_eq!(read(&ours, "same"), (Some("1".into()), Some(hash("1"))));
        assert_eq!(read(&ours, "other"), (Some("2".into()), Some(hash("2"))));
        // On a commit that pins what we have, it is a link again.
        checkout("theirs", ["1", "2"]);
        lend(&ours, &theirs).unwrap();
        for (name, digit) in [("same", "1"), ("other", "2")] {
            assert_eq!(read(&theirs, name), (Some(digit.into()), Some(hash(digit))));
            assert!(
                fs::symlink_metadata(theirs.path("external").join(name).join("v1")).unwrap().is_symlink()
            );
        }
        fs::remove_dir_all(&base).unwrap();
    }
}
