//! The programs that commands run again and again, built for speed: the generators, the readers of texts, and what finds words; and those of the suites and the comparisons, which are not. Cargo builds a crate
//! with the features that the packages of one call ask for, so that a call for one package would put another program in the same place than a call for all
//! of them. So each is built as with the whole workspace, whoever else is asked for (`build_of`), and whoever knows one by its bytes finds it as it was (spec 003 FR8, spec 004 FR10).
//!
//! A checkout keeps them by the number of their sources, and `cargo xtask` with them, for the other trees of the repository that it looks at: that of the commit which a branch starts from has nearly always the
//! same programs as the branch, and what differs was mostly built here for an earlier branch. Building them a second time in that tree took minutes of a landing.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Condvar, Mutex};

use anyhow::{Context as _, Result, ensure};

use crate::cli::Verdict;
use crate::reach::{self, TOOLS};
use crate::repo::{self, Repo};
use crate::tree::Tree;
use crate::{generate, layout, own_suites, room, second_tree, words};

/// Where they are in a checkout.
pub const PLACE: &str = "target/release";

/// Where those of other commits are kept, each in a directory with the number of its sources, and how many of each stay.
const KEPT: &str = "target/programs";
const MOST: usize = 24;
const USED: &str = "used";

/// Where cargo puts what is not built for speed.
const BUILT: &str = "target/debug";

/// Says to `cargo xtask` of another tree which checkout has started it, and keeps the programs for both.
const KEEPER: &str = "LEAN_WEB_KEEPER";

/// Says to a step of a landing that the programs of the crates of this checkout are built, and that nothing changes them while it runs.
pub const THERE: &str = "LEAN_WEB_BUILT_IN";

/// The checkout that has started this program in another tree with the programs that it keeps; none for a program that somebody has started by cargo.
fn keeper() -> Option<Repo> {
    std::env::var_os(KEEPER).map(|root| Repo { root: root.into() })
}

/// Whether this program comes from what a checkout keeps: then it was built from the sources of the tree that it is about, wherever that was.
pub fn is_kept() -> bool {
    keeper().is_some()
}

/// `cargo xtask` of another tree of this repository, about that tree: as this checkout keeps it, and built now when it doesn't have it yet.
pub fn tools(repo: &Repo, other: &Repo) -> Result<Command> {
    let program = keep_one(repo, other, &Tree::load(other)?, TOOLS)?;
    let mut command = second_tree::command(&program, &other.root);
    // It finds its checkout by its package, as when cargo has started it.
    command.env("CARGO_MANIFEST_DIR", other.path("xtask")).env(KEEPER, &repo.root);
    Ok(command)
}

/// The program of the crate of a suite, about this checkout: cargo builds it now and starts it, or it is taken from the checkout that has started this program.
pub fn of_a_suite(repo: &Repo, package: &str) -> Result<Command> {
    let Some(keeper) = keeper() else { return Ok(not_for_speed(repo, package)) };
    let program = keep_one(&keeper, repo, &Tree::load(repo)?, package)?;
    Ok(second_tree::command(&beside_its_own(&keeper, &program, package)?, &repo.root))
}

/// The program of a crate that is not built for speed: what a suite runs, or a comparison. In a landing it is there already (`build_for`) and is started as it is. Cargo lets one process at a time look whether something is to be built, and
/// each of 20 suites waited a minute for clippy and the tests, with a fifth of the machine kept for it (Jan 1 2027).
pub fn not_for_speed(repo: &Repo, package: &str) -> Command {
    started(repo, package, std::env::var_os(THERE).as_deref().map(Path::new))
}

/// `there` is the checkout whose programs are built, when somebody has said that.
fn started(repo: &Repo, package: &str, there: Option<&Path>) -> Command {
    let program = repo.path(BUILT).join(package);
    if there == Some(&repo.root) && program.is_file() {
        return second_tree::command(&program, &repo.root);
    }
    let mut command = repo::cargo(repo);
    command.args(run_of(package));
    command
}

/// What cargo is told to build the programs of these packages as it does when it builds the whole workspace, whoever else is asked for. Told `--package`, it gives a crate from outside only the features that the crates of that call ask for, and a program is another one with each
/// neighbor: in a landing of Jan 2 2027, 46 of 56 suites ran again for nothing else. And it did something else there: one crate asked that `serde_json` read decimal numbers to the last bit, so how all others read them depended on whether that one was in the same call.
pub fn build_of<'a>(packages: impl IntoIterator<Item = &'a str>) -> Vec<&'a str> {
    let all = packages.into_iter().flat_map(|package| ["--bin", package]);
    ["build", "--quiet", "--workspace"].into_iter().chain(all).collect()
}

/// The same for one that cargo starts, whose words follow: it looks for a program in all packages, and then goes by the features of the whole workspace.
pub fn run_of(package: &str) -> [&str; 5] {
    ["run", "--quiet", "--bin", package, "--"]
}

/// Build the programs of these crates in one call, before several steps start them beside each other.
pub fn build_for(repo: &Repo, packages: &BTreeSet<String>) -> Result<bool> {
    if packages.is_empty() {
        return Ok(true);
    }
    let mut build = repo::cargo(repo);
    repo::run(build.args(build_of(packages.iter().map(String::as_str))))
}

/// `cargo xtask build --programs [<crate>…]`: the generators, the readers of the texts and what finds words, which are kept for the commit that starts from this one, and the programs of these crates, which a suite or a comparison starts. Whoever starts several
/// commands beside each other has this built first, and says so to them (`are_there`): cargo lets one process at a time build.
pub fn build(repo: &Repo, packages: &[String]) -> Result<Verdict> {
    Programs::build(repo)?.keep(repo)?;
    Ok(Verdict::pass_if(build_for(repo, &packages.iter().cloned().collect())?))
}

/// Say to a command of this program that it is the one that builds them.
pub fn are_to_be_built(command: &mut Command) -> &mut Command {
    command.env_remove(THERE)
}

/// Say to a command of this program that those are built.
pub fn are_there<'a>(repo: &Repo, command: &'a mut Command) -> &'a mut Command {
    command.env(THERE, &repo.root)
}

/// Whether somebody has said that the programs of this checkout are built, so that none is built while it is started.
pub fn are_built(repo: &Repo) -> bool {
    std::env::var_os(THERE).is_some_and(|there| Path::new(&there) == repo.root)
}

/// The program of the crate of a suite as it lies there, and where the crates keep what they compile of other programs (`conformance::once`).
pub fn places_of(package: &str) -> (String, String) {
    (format!("{BUILT}/{package}"), format!("{BUILT}/{}", conformance::COMPILED))
}

/// Such a program where those of the checkout are. The crates of some suites compile what they compare with from its sources, once, and keep that beside their program (mbrotli takes two minutes, FFmpeg one):
/// so what this checkout has made for its own is there for that of another commit, too.
fn beside_its_own(repo: &Repo, program: &Path, package: &str) -> Result<PathBuf> {
    let place = repo.path(BUILT).join(format!("{package}-of-another-commit"));
    put(program, &place)?;
    Ok(place)
}

/// Keep `cargo xtask` and the programs of the suites, too, for the commit that starts from this one.
pub fn keep_tools(repo: &Repo) -> Result<()> {
    let tree = Tree::load(repo)?;
    let suites = own_suites::all(&tree)?.into_iter().map(|suite| suite.package);
    let all: BTreeSet<String> = suites.chain([TOOLS.to_string()]).collect();
    all.iter().try_for_each(|package| keep_one(repo, repo, &tree, package).map(|_| ()))
}

/// Have a program of another tree be among what this checkout keeps, and say where: `cargo xtask`, or that of the crate of a suite, which are built for whoever changes them and not for speed.
fn keep_one(repo: &Repo, other: &Repo, tree: &Tree, package: &str) -> Result<PathBuf> {
    let own = reach::number_of(tree, package)?;
    let place = repo.path(KEPT).join(package).join(&own);
    let program = place.join(package);
    if !program.is_file() {
        let number = |tree: &Repo| reach::number_of(&Tree::load(tree)?, package);
        // It is built in this checkout when that has the same, for there it is mostly built already.
        let there = if other.root != repo.root && number(repo)? == own { repo } else { other };
        let mut build = second_tree::cargo(&there.root);
        // Cargo starts `cargo xtask` by its package from wherever somebody is (`.cargo/config.toml`), so that is how it is mostly built already.
        let words = if package == TOOLS {
            vec!["build", "--quiet", "--package", package]
        } else {
            build_of([package])
        };
        let built = repo::output(build.args(words));
        built.with_context(|| format!("{package} does not build"))?;
        ensure!(number(there)? == own, "the sources of {package} have changed while it was built");
        put(&there.path(BUILT).join(package), &program)?;
    }
    std::fs::write(place.join(USED), "")?;
    forget_old(&repo.path(KEPT).join(package))?;
    Ok(program)
}

/// The programs of a checkout, built now. There is no other way to start one: what lies in `target/release` can be of an earlier commit, and in a
/// tree where nobody has built anything there is none.
#[derive(Clone)]
pub struct Programs {
    root: PathBuf,
    /// Where each is, for a tree that has not built all of its own.
    kept: BTreeMap<String, PathBuf>,
}

/// The programs that somebody is building for `Programs::kept`, by their directories: each is built once, and the others who need it wait.
static BUILDING: (Mutex<BTreeSet<PathBuf>>, Condvar) = (Mutex::new(BTreeSet::new()), Condvar::new());

impl Programs {
    /// All of them; an error when they do not build.
    pub fn build(repo: &Repo) -> Result<Programs> {
        Programs::build_these(repo, &all(&Tree::load(repo)?)?)
    }

    /// These alone, for whoever needs no others: one that wants a library and nothing else.
    pub fn build_these(repo: &Repo, packages: &BTreeSet<String>) -> Result<Programs> {
        if let Some(keeper) = keeper() {
            return Programs::kept_of(&keeper, repo, packages);
        }
        // Who has started this step has built all of them (`are_there`).
        let own = Programs { root: repo.root.clone(), kept: BTreeMap::new() };
        let there = std::env::var_os(THERE);
        if own.are_built_for(there.as_deref().map(Path::new), packages) {
            return Ok(own);
        }
        let mut build = repo::cargo(repo);
        build.args(build_of(packages.iter().map(String::as_str))).arg("--release");
        room::said(&mut build, room::A_BUILD)
            .context("the generators and the readers of the texts do not build")?;
        Ok(own)
    }

    /// Whether `there` is this checkout, in which somebody has just built everything, and has all of these programs.
    fn are_built_for(&self, there: Option<&Path>, packages: &BTreeSet<String>) -> bool {
        there == Some(&self.root) && packages.iter().all(|package| self.path(package).is_file())
    }

    /// These programs, wherever they are, to be started at the root of another checkout.
    pub fn at(repo: &Repo, programs: impl Iterator<Item = (String, PathBuf)>) -> Programs {
        Programs { root: repo.root.clone(), kept: programs.collect() }
    }

    /// Keep these for other trees: the commit whose programs they are is the base of what comes next.
    pub fn keep(&self, repo: &Repo) -> Result<()> {
        let tree = Tree::load(repo)?;
        for package in self::all(&tree)? {
            let place = repo.path(KEPT).join(&package).join(reach::number_of(&tree, &package)?);
            if !place.join(&package).is_file() {
                put(&self.path(&package), &place.join(&package))?;
            }
            std::fs::write(place.join(USED), "")?;
            forget_old(&repo.path(KEPT).join(&package))?;
        }
        Ok(())
    }

    /// Those of these packages in another tree of this repository. Sixteen branches have the same programs, but for the few that each of them changes, so `repo` keeps every program by a number of its
    /// sources, wherever it was built. What nobody has built yet is built in that tree.
    pub fn kept_of(repo: &Repo, other: &Repo, packages: &BTreeSet<String>) -> Result<Programs> {
        let tree = Tree::load(other)?;
        let mut all: BTreeMap<String, PathBuf> = BTreeMap::new();
        for package in packages {
            let place = repo.path(KEPT).join(package).join(reach::number_of(&tree, package)?);
            all.insert(package.clone(), place);
        }
        let build = |packages: &[&String]| -> Result<()> {
            let mut build = second_tree::cargo(&other.root);
            build.args(build_of(packages.iter().map(|package| package.as_str()))).arg("--release");
            room::said(&mut build, room::A_BUILD)
                .context("the generators and the readers of the texts do not build")?;
            for package in packages {
                put(&other.path(PLACE).join(package), &all[*package].join(package))?;
            }
            Ok(())
        };
        bring(&all, &build)?;
        for (package, directory) in &all {
            // A program that runs cannot be opened for writing: what stands beside it says when it was used last.
            std::fs::write(directory.join(USED), "")?;
            forget_old(&repo.path(KEPT).join(package))?;
        }
        let kept = all.into_iter().map(|(package, directory)| (package.clone(), directory.join(package)));
        Ok(Programs { root: other.root.clone(), kept: kept.collect() })
    }

    /// Where they are in this checkout, and nothing is built: for whoever says what is started when they are, and for a test that starts none or puts its own there.
    pub fn as_they_are(repo: &Repo) -> Programs {
        Programs { root: repo.root.clone(), kept: BTreeMap::new() }
    }

    /// The program of a crate.
    pub fn path(&self, package: &str) -> PathBuf {
        let own = || self.root.join(PLACE).join(package);
        self.kept.get(package).cloned().unwrap_or_else(own)
    }

    /// The program of a crate, started at the root of its checkout.
    pub fn command(&self, package: &str) -> Command {
        let mut command = Command::new(self.path(package));
        command.current_dir(&self.root);
        command
    }
}

/// Have every program be in its directory. What nobody else is building, `build` builds, all of it in one call.
fn bring(all: &BTreeMap<String, PathBuf>, build: &dyn Fn(&[&String]) -> Result<()>) -> Result<()> {
    let (building, has_ended) = &BUILDING;
    let is_missing = |(package, directory): &(&String, &PathBuf)| !directory.join(package).is_file();
    loop {
        let mut now = building.lock().expect("no thread panicked");
        let missing: Vec<(&String, &PathBuf)> = all.iter().filter(is_missing).collect();
        if missing.is_empty() {
            return Ok(());
        }
        let own: Vec<(&String, &PathBuf)> =
            missing.into_iter().filter(|(_, directory)| now.insert((*directory).clone())).collect();
        if own.is_empty() {
            // Whoever builds them says when that has ended. When it has failed, it is tried here, too.
            drop(has_ended.wait(now).expect("no thread panicked"));
            continue;
        }
        drop(now);
        let built = build(&own.iter().map(|(package, _)| *package).collect::<Vec<_>>());
        let mut now = building.lock().expect("no thread panicked");
        for (_, directory) in own {
            now.remove(directory);
        }
        has_ended.notify_all();
        drop(now);
        built?;
    }
}

/// A program at another place too, which is there whole or not at all. It is a link: cargo puts another file in the place of one that it builds again, and one that is
/// written here could not be started while another thread starts something, which has it open for a moment.
fn put(from: &Path, to: &Path) -> Result<()> {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let directory = to.parent().context("a program is in a directory")?;
    std::fs::create_dir_all(directory).with_context(|| format!("creating {}", directory.display()))?;
    // Somebody else can put the same one there at the same time.
    let number = NEXT.fetch_add(1, Ordering::Relaxed);
    let part = to.with_extension(format!("part-{}-{number}", std::process::id()));
    let _ = std::fs::remove_file(&part);
    std::fs::hard_link(from, &part).with_context(|| format!("linking {}", from.display()))?;
    std::fs::rename(&part, to).with_context(|| format!("writing {}", to.display()))?;
    // Where the same program stands there already, both names are of one file, and giving it the other one takes none away.
    let _ = std::fs::remove_file(&part);
    Ok(())
}

/// Of the programs of a crate, those that were used last stay.
fn forget_old(directory: &Path) -> Result<()> {
    let mut all = Vec::new();
    for entry in std::fs::read_dir(directory)? {
        let place = entry?.path();
        // One that is being built has none yet.
        if let Ok(used) = std::fs::metadata(place.join(USED)).and_then(|about| about.modified()) {
            all.push((used, place));
        }
    }
    all.sort();
    for (_, old) in all.iter().rev().skip(MOST) {
        // Another thread may have removed it.
        let _ = std::fs::remove_dir_all(old);
    }
    Ok(())
}

/// The crates whose programs these are.
fn all(tree: &Tree) -> Result<BTreeSet<String>> {
    let readers = layout::all_crates(tree)?.into_iter().filter(|own| own.metadata.coverage.is_some());
    let generators = generate::packages(tree)?.into_keys();
    Ok(readers.map(|own| own.name).chain(generators).chain([words::PACKAGE.to_string()]).collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::repo::Scratch;

    /// spec 004 FR10: a program is the same one whoever else is built by the same call, and when cargo starts it, although the crates that are asked for together want other features of one that they share.
    #[test]
    fn a_program_has_the_features_of_the_whole_workspace() {
        let scratch = Scratch::new("features");
        let repo = &scratch.0;
        let library = "[package]\nname = \"shared\"\nedition = \"2024\"\n[features]\nexact = []\n";
        let package = |name: &str, features: &str| {
            format!(
                "[package]\nname = \"{name}\"\nedition = \"2024\"\n[dependencies]\nshared = {{ path = \"../shared\"{features} }}\n"
            )
        };
        for (path, text) in [
            ("Cargo.toml", "[workspace]\nresolver = \"3\"\nmembers = [\"crates/*\"]\n".to_string()),
            ("crates/shared/Cargo.toml", library.to_string()),
            (
                "crates/shared/src/lib.rs",
                "pub const IS_EXACT: bool = cfg!(feature = \"exact\");\n".to_string(),
            ),
            ("crates/one/Cargo.toml", package("one", "")),
            ("crates/one/src/main.rs", "fn main() { print!(\"{}\", shared::IS_EXACT) }\n".to_string()),
            ("crates/two/Cargo.toml", package("two", ", features = [\"exact\"]")),
            ("crates/two/src/main.rs", "fn main() { print!(\"{}\", shared::IS_EXACT) }\n".to_string()),
        ] {
            std::fs::create_dir_all(repo.path(path).parent().unwrap()).unwrap();
            std::fs::write(repo.path(path), text).unwrap();
        }
        let cargo = |words: &[&str]| -> String {
            let mut command = second_tree::cargo(&repo.root);
            // The toolchain of this build, which that directory does not name.
            command.env("RUSTUP_TOOLCHAIN", std::env::var_os("RUSTUP_TOOLCHAIN").unwrap_or_default());
            repo::output(command.env("CARGO_NET_OFFLINE", "true").args(words)).unwrap()
        };
        let says = || repo::output(&mut Command::new(repo.path(BUILT).join("one"))).unwrap();
        cargo(&["build", "--quiet", "--package", "one"]);
        assert_eq!(says(), "false", "cargo unites the features by itself now");
        cargo(&build_of(["one"]));
        assert_eq!(says(), "true");
        let alone = std::fs::read(repo.path(BUILT).join("one")).unwrap();
        cargo(&build_of(["one", "two"]));
        assert!(std::fs::read(repo.path(BUILT).join("one")).unwrap() == alone);
        assert_eq!(cargo(&run_of("one")), "true");
        assert!(std::fs::read(repo.path(BUILT).join("one")).unwrap() == alone);
    }

    /// spec 003 FR8: the generators, the readers of texts and what finds words are built by one call.
    #[test]
    fn programs_are_built_by_one_call() {
        let tree = Tree::load(&Repo::find().unwrap()).unwrap();
        let all = all(&tree).unwrap();
        for package in ["notation", "unicode", "wasm-gen", "rfc-text", "pdf-text", "words"] {
            assert!(all.contains(package), "{package}");
        }
        assert!(!all.contains("xtask") && !all.contains("conformance"));
    }

    /// spec 006 FR15: what several need is built once, also when they ask at the same time, and by another one when the first cannot.
    #[test]
    fn a_program_is_built_once() {
        let place = std::env::temp_dir().join(format!("lean-web-programs-{}", std::process::id()));
        let all = |names: &[&str]| -> BTreeMap<String, PathBuf> {
            names.iter().map(|name| (name.to_string(), place.join(name).join("number"))).collect()
        };
        let built = Mutex::new(Vec::new());
        let build = |packages: &[&String]| -> Result<()> {
            for package in packages {
                std::thread::sleep(std::time::Duration::from_millis(20));
                let directory = place.join(package).join("number");
                std::fs::create_dir_all(&directory)?;
                std::fs::write(directory.join(package), "program")?;
                built.lock().unwrap().push(package.to_string());
            }
            Ok(())
        };
        std::thread::scope(|scope| {
            for names in [&["a", "b"][..], &["b", "c"], &["a", "c"]] {
                let (all, build) = (&all, &build);
                scope.spawn(move || bring(&all(names), build).unwrap());
            }
        });
        built.lock().unwrap().sort();
        assert_eq!(*built.lock().unwrap(), ["a", "b", "c"]);
        // One that fails leaves it to the next.
        assert!(bring(&all(&["d"]), &|_| anyhow::bail!("no")).is_err());
        bring(&all(&["d"]), &build).unwrap();
        assert_eq!(built.lock().unwrap().len(), 4);
        std::fs::remove_dir_all(&place).unwrap();
    }

    /// spec 003 FR8, spec 004 FR25: `cargo xtask` of another tree is the one that is built from the same sources: a change to them makes another one, also to the Lean that is in it, and a change to what it only
    /// reads when it runs does not. It is told whose checkout it is about and who keeps the programs, and nothing of the build of this one.
    #[test]
    fn the_tools_of_a_commit_are_built_once() {
        let lock = "[[package]]\nname = \"xtask\"\ndependencies = [\"b\"]\n[[package]]\nname = \"b\"\n";
        let files = [
            ("Cargo.toml", "[workspace]"),
            ("Cargo.lock", lock),
            ("crates/b/Cargo.toml", "[package]\nname = \"b\""),
            ("crates/b/src/lib.rs", "// b"),
            ("xtask/Cargo.toml", "[package]\nname = \"xtask\""),
            ("xtask/src/main.rs", "fn main() {}"),
            ("xtask/lean/Callers.lean", "-- a"),
            ("xtask/lanes.toml", "[a]"),
        ];
        let number = |path: &str, text: &str| {
            let files = files.map(|(own, before)| (own, if own == path { text } else { before }));
            reach::number_of(&Tree::of(&files), TOOLS).unwrap()
        };
        let own = number("", "");
        assert_eq!(number("xtask/lanes.toml", "[b]"), own);
        for path in
            ["xtask/src/main.rs", "xtask/lean/Callers.lean", "xtask/Cargo.toml", "crates/b/src/lib.rs"]
        {
            assert_ne!(number(path, "[package]\nname = \"b\"\n# another"), own, "{path}");
        }
        // What is there already is taken: here is nothing that could be built.
        let scratch = Scratch::new("tools");
        let repo = &scratch.0;
        let committed: Vec<(&str, Option<&str>)> = files
            .iter()
            .map(|(path, text)| (*path, Some(*text)))
            .chain([(".gitignore", Some("target/"))])
            .collect();
        scratch.commit(&committed, "One");
        let own = reach::number_of(&Tree::load(repo).unwrap(), TOOLS).unwrap();
        let place = repo.path(KEPT).join(TOOLS).join(&own);
        std::fs::create_dir_all(&place).unwrap();
        std::fs::write(place.join(TOOLS), "program").unwrap();
        let command = tools(repo, repo).unwrap();
        assert_eq!(Path::new(command.get_program()), place.join(TOOLS));
        let of = |name: &str| command.get_envs().find(|(own, _)| *own == name).map(|(_, value)| value);
        assert_eq!(of("CARGO_MANIFEST_DIR"), Some(Some(repo.path("xtask").as_os_str())));
        assert_eq!(of(KEEPER), Some(Some(repo.root.as_os_str())));
        // What cargo says to its own programs doesn't reach it, where cargo has started this.
        if std::env::var_os("CARGO_PKG_NAME").is_some() {
            assert_eq!(of("CARGO_PKG_NAME"), Some(None));
        }
        // Several suites of one crate ask for its program at once. It is where those of the checkout are, with what they have made.
        let beside = || beside_its_own(repo, &place.join(TOOLS), "a-tests").unwrap();
        let all: Vec<PathBuf> = std::thread::scope(|scope| {
            let threads: Vec<_> = (0..8).map(|_| scope.spawn(beside)).collect();
            threads.into_iter().map(|thread| thread.join().unwrap()).collect()
        });
        assert!(all.iter().all(|path| path.parent() == Some(&repo.path("target/debug"))), "{all:?}");
        assert_eq!(std::fs::read(&all[0]).unwrap(), b"program");
        assert_eq!(std::fs::read_dir(repo.path("target/debug")).unwrap().count(), 1);
        // Another one is built, which nothing here can do.
        std::fs::write(repo.path("xtask/src/main.rs"), "fn main() { no }").unwrap();
        assert!(tools(repo, repo).unwrap_err().to_string().contains("xtask does not build"));
    }

    /// spec 004 FR10, spec 002 FR10: a step of a landing starts the program of a suite as it was built before the steps, for each that asks cargo waits for all others that do. Everybody else has cargo look whether it is to be built, and so has such a step
    /// when it is not there, or when somebody has said it of another checkout.
    #[test]
    fn steps_start_what_was_built_for_them() {
        let scratch = Scratch::new("for-steps");
        let repo = &scratch.0;
        let program = repo.path(BUILT).join("a-tests");
        let of = |there: Option<&Path>| {
            let command = started(repo, "a-tests", there);
            (PathBuf::from(command.get_program()), command.get_args().count())
        };
        let other = repo.path("another");
        let by_cargo = of(None);
        assert_ne!(by_cargo.0, program);
        assert_eq!(by_cargo.1, 5);
        assert_eq!(of(Some(&repo.root)), by_cargo, "it is not there");
        std::fs::create_dir_all(program.parent().unwrap()).unwrap();
        std::fs::write(&program, "program").unwrap();
        assert_eq!(of(Some(&repo.root)), (program, 0));
        // The generators and the readers of the texts too: all that are asked for, or cargo looks.
        let own = Programs::as_they_are(repo);
        let packages = |names: &[&str]| names.iter().map(ToString::to_string).collect::<BTreeSet<String>>();
        let has = |there: Option<&Path>, names: &[&str]| own.are_built_for(there, &packages(names));
        assert!(!has(Some(&repo.root), &["a-gen"]));
        std::fs::create_dir_all(own.path("a-gen").parent().unwrap()).unwrap();
        std::fs::write(own.path("a-gen"), "program").unwrap();
        assert!(has(Some(&repo.root), &["a-gen"]));
        assert!(
            !has(Some(&repo.root), &["a-gen", "b-gen"])
                && !has(None, &["a-gen"])
                && !has(Some(&other), &["a-gen"])
        );
        assert_eq!((of(None), of(Some(&other))), (by_cargo.clone(), by_cargo));
        let mut command = Command::new("x");
        let said = are_there(repo, &mut command)
            .get_envs()
            .next()
            .map(|(name, value)| (name.to_owned(), value.map(ToOwned::to_owned)));
        assert_eq!(said, Some((THERE.into(), Some(repo.root.clone().into()))));
    }

    /// spec 003 FR8: whoever starts one of these programs has had it built: nobody else says where they are.
    #[test]
    fn nobody_starts_a_program_that_is_not_built() {
        let tree = Tree::load(&Repo::find().unwrap()).unwrap();
        let place = ["target", "release"].join("/");
        for (path, text) in tree.under("xtask/src/", ".rs") {
            let without_tests = text.split("#[cfg(test)]\nmod tests").next().unwrap_or_default();
            assert!(path == "xtask/src/programs.rs" || !without_tests.contains(&place), "{path}");
        }
    }

    /// spec 003 FR8, spec 006 FR15: a program is known by what it is built from: another file of a crate that it needs, or another package from outside, makes another
    /// one of it, and nothing else does. So none of these crates, nor of those of the suites, whose programs are started for another commit too, may take in a file from outside of its directory, or say where
    /// it was built, but in its tests.
    #[test]
    fn a_program_is_what_its_crates_have() {
        let lock = "[[package]]\nname = \"a\"\ndependencies = [\"b\", \"x\"]\n[[package]]\nname = \"b\"\n\
            [[package]]\nname = \"c\"\n[[package]]\nname = \"x\"\nversion = \"1\"\n";
        let files = [
            ("Cargo.toml", "[workspace]"),
            ("Cargo.lock", lock),
            ("crates/a/Cargo.toml", "[package]\nname = \"a\""),
            ("crates/a/src/main.rs", "fn main() {}"),
            ("crates/b/Cargo.toml", "[package]\nname = \"b\""),
            ("crates/b/src/lib.rs", "// b"),
            ("crates/c/Cargo.toml", "[package]\nname = \"c\""),
            ("docs/a.md", "a"),
        ];
        let number = |path: &str, from: &str, to: &str| {
            let mut tree = Tree::of(&files);
            let text = tree.files.get_mut(path).unwrap();
            assert!(text.contains(from), "{path}");
            *text = text.replace(from, to);
            reach::number_of(&tree, "a").unwrap()
        };
        let own = number("docs/a.md", "a", "a");
        for (path, from, to, is_another) in [
            ("crates/a/src/main.rs", "{}", "{ }", true),
            ("crates/b/src/lib.rs", "b", "c", true),
            ("Cargo.lock", "\"1\"", "\"2\"", true),
            ("Cargo.toml", "workspace", "workspace ", true),
            ("crates/c/Cargo.toml", "\"c\"", "\"c\" ", false),
            ("docs/a.md", "a", "b", false),
        ] {
            assert_eq!(number(path, from, to) != own, is_another, "{path}: {to}");
        }
        let tree = Tree::load(&Repo::find().unwrap()).unwrap();
        let suites = own_suites::all(&tree).unwrap().into_iter().map(|suite| suite.package);
        let kept: Vec<String> = suites.chain(all(&tree).unwrap()).collect();
        assert!(kept.iter().any(|package| package == "shaders-tests"));
        for directory in generate::directories_of(&tree, kept).unwrap() {
            for (path, text) in tree.under(&directory, ".rs") {
                let (inside, name) = path.trim_end_matches(".rs").rsplit_once('/').unwrap();
                let is_a_test = format!("#[cfg(test)]\nmod {name};");
                if tree.under(&format!("{inside}/"), ".rs").any(|(_, text)| text.contains(&is_a_test)) {
                    continue;
                }
                let own = text.split("#[cfg(test)]\n").next().unwrap_or_default();
                for outside in ["CARGO_MANIFEST_DIR", "include_str!(\"../../", "include_bytes!(\"../../"] {
                    assert!(!own.contains(outside), "{path} has {outside}");
                }
            }
        }
    }
}
