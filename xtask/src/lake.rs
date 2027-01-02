//! Building the Lean side with Lake. The generated Lean is not committed, so every build starts by
//! writing it (spec 003 FR8).

use anyhow::{Context as _, Result, bail, ensure};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use crate::cli::{Args, Verdict};
use crate::repo::{self, Repo};
use crate::stock::{self, Toolchain};
use crate::{deps, generate, processes, programs, pushed, starts, tree};

/// Every Lean library, warnings refused.
pub fn build_all(repo: &Repo) -> Result<Verdict> {
    build_libraries(repo, &[])
}

/// These Lean libraries, or all of them without one, warnings refused.
pub fn build_libraries(repo: &Repo, libraries: &[&str]) -> Result<Verdict> {
    lake(repo, STRICT, libraries)
}

/// How the checks build: warnings are refused.
const STRICT: &[&str] = &["--quiet", "--wfail"];

/// `cargo xtask build [<target>...]`: warnings are refused unless they are asked for.
pub fn build(repo: &Repo, args: &Args) -> Result<Verdict> {
    let verdict = build_what(repo, args)?;
    // Whoever builds has written something, and a step of a landing has nothing to say of that.
    if !generate::is_there()
        && let Some(what) = pushed::said(repo)?
    {
        println!("{what}");
    }
    Ok(verdict)
}

fn build_what(repo: &Repo, args: &Args) -> Result<Verdict> {
    let targets: Vec<&str> = args.positional.iter().map(String::as_str).collect();
    let also: BTreeSet<&str> = args.values("also").iter().map(String::as_str).collect();
    let is_of_slean = !also.is_empty() || args.flag("no-library");
    if args.flag("programs") {
        ensure!(
            !is_of_slean && !args.flag("stock") && !args.flag("times"),
            "`--programs` is for what cargo builds"
        );
        return programs::build(repo, &args.positional);
    }
    if let Some(base) = args.value("changed") {
        ensure!(
            args.flag("stock") && targets.is_empty() && !is_of_slean && !args.flag("from-nothing"),
            "`--changed <rev>` goes with `--stock` alone"
        );
        return stock::try_changed(repo, base);
    }
    if args.flag("stock") {
        ensure!(!args.flag("allow-warnings"), "what judges the theorems takes no warnings");
        ensure!(!is_of_slean, "`--also` and `--no-library` are for slean's build: what runs is built by it");
        // Whoever builds all of it from nothing and measures later is the cycle, which has a step for that.
        let times = match (args.flag("times-later"), args.flag("from-nothing")) {
            (false, _) => stock::Times::Now,
            (true, false) => stock::Times::Later,
            (true, true) => stock::Times::AtTheEnd,
        };
        return stock::build(repo, &targets, args.flag("from-nothing"), times);
    }
    ensure!(
        !args.flag("from-nothing") && !args.flag("times-later"),
        "`--from-nothing` and `--times-later` are for `--stock`"
    );
    if args.flag("times") {
        ensure!(!is_of_slean, "`--times` is about what stock Lean has built");
        return stock::measure(repo, &targets);
    }
    if is_of_slean {
        ensure!(!args.flag("allow-warnings"), "what a landing builds takes no warnings");
        // Without a library, only what is asked for by name is built.
        let targets = match args.flag("no-library") {
            true => also.iter().map(ToString::to_string).collect(),
            false => with_programs(repo, &targets, &also)?,
        };
        if lake(repo, STRICT, &targets.iter().map(String::as_str).collect::<Vec<_>>())? == Verdict::Fail {
            return Ok(Verdict::Fail);
        }
        // Others start these programs for every processor.
        return Ok(tree::report("starts", &mut starts::check(repo, &also.into_iter().collect::<Vec<_>>())?));
    }
    let options: &[&str] = if args.flag("allow-warnings") { &[] } else { &["--wfail"] };
    lake(repo, options, &targets)
}

/// `lake build`, on Lean generated just now: as much of it as these targets need.
pub fn lake(repo: &Repo, options: &[&str], targets: &[&str]) -> Result<Verdict> {
    if generate::write_for(repo, targets)? == Verdict::Fail {
        return Ok(Verdict::Fail);
    }
    build_generated(repo, options, targets, threads())
}

/// slean builds these modules and what they import, on the generated Lean that there is.
pub fn build_modules(repo: &Repo, modules: &BTreeSet<String>) -> Result<Verdict> {
    if modules.is_empty() {
        return Ok(Verdict::Pass);
    }
    let targets: Vec<String> = modules.iter().map(|module| format!("+{module}")).collect();
    let targets: Vec<&str> = targets.iter().map(String::as_str).collect();
    build_generated(repo, STRICT, &targets, threads())
}

/// The names for one call of Lake that builds these libraries, or all of them without one, and these programs: a program's modules
/// are compiled then while other modules are still built.
fn with_programs(repo: &Repo, libraries: &[&str], programs: &BTreeSet<&str>) -> Result<Vec<String>> {
    let mut targets = or_all(repo, libraries)?;
    if targets.is_empty() && !programs.is_empty() {
        // Lake builds everything for no name, and has no name for everything.
        targets = everything(repo)?;
    }
    targets.extend(programs.iter().map(|program| program.to_string()));
    Ok(targets)
}

/// These libraries, or for none of them what Lake is asked for to build all that can be made here: nothing, for which it builds everything,
/// unless some are made from a text that nobody can fetch. Those are here with their text, and in no build that has no names.
pub fn or_all(repo: &Repo, libraries: &[&str]) -> Result<Vec<String>> {
    let by_hand = if libraries.is_empty() { generate::made_by_hand_here(repo)? } else { BTreeSet::new() };
    let mut names: Vec<String> = libraries.iter().map(|library| library.to_string()).collect();
    if !by_hand.is_empty() {
        names.extend(everything(repo)?.into_iter().chain(by_hand));
    }
    Ok(names)
}

/// What Lake builds when it is given no name, by name.
fn everything(repo: &Repo) -> Result<Vec<String>> {
    let lakefile = std::fs::read_to_string(repo.path("lakefile.toml")).context("reading lakefile.toml")?;
    let targets = deps::default_targets(&lakefile.parse().context("reading lakefile.toml")?);
    ensure!(!targets.is_empty(), "lakefile.toml has no `defaultTargets`");
    Ok(targets)
}

/// slean's build of what is there, with this many threads.
fn build_generated(repo: &Repo, options: &[&str], targets: &[&str], threads: u64) -> Result<Verdict> {
    let targets = or_all(repo, targets)?;
    let pinned = Toolchain::pinned(repo)?;
    leave_no_others(&repo.path(BUILD), &pinned.program("lean"))?;
    let mut command = pinned.lake(repo, threads);
    // slean keeps a module in a file of its own form. With this it also writes the files that stock Lean writes, which
    // `compare-builds` reads (spec 005 FR11).
    command.env("SLEAN_PACK", "0").arg("build").args(options).args(targets);
    if !repo::run(&mut command)? {
        return Ok(Verdict::Fail);
    }
    ensure_its_own(&repo.path(BUILD), &pinned.program("lean"))?;
    Ok(Verdict::Pass)
}

/// Remove what is built when another Lean has built some of it. Lake takes slean and stock Lean of one version for the same, for
/// both say the same commit of Lean, and builds nothing again when it is the other one's turn.
pub fn leave_no_others(build: &Path, lean: &Path) -> Result<()> {
    let others = built_by_others(build, lean)?;
    if !others.is_empty() {
        println!(
            "everything is built again: another Lean than {} has built {} modules",
            lean.display(),
            others.len()
        );
        std::fs::remove_dir_all(build).with_context(|| format!("removing {}", build.display()))?;
    }
    Ok(())
}

/// Every module there is was built by this Lean.
pub fn ensure_its_own(build: &Path, lean: &Path) -> Result<()> {
    let others = built_by_others(build, lean)?;
    let Some(first) = others.first() else { return Ok(()) };
    bail!(
        "{} does not say that {} has built the module, and {} others neither",
        first.display(),
        lean.display(),
        others.len() - 1
    )
}

/// The modules that this Lean has not built, by the traces that Lake keeps beside them, which have the command.
fn built_by_others(build: &Path, lean: &Path) -> Result<Vec<PathBuf>> {
    let mut others = Vec::new();
    let mut open = vec![build.join(MODULES)];
    open.retain(|directory| directory.is_dir());
    while let Some(directory) = open.pop() {
        for entry in
            std::fs::read_dir(&directory).with_context(|| format!("reading {}", directory.display()))?
        {
            let path = entry?.path();
            if path.is_dir() {
                open.push(path);
            } else if path.extension().is_some_and(|extension| extension == "trace") {
                let text =
                    std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
                if !is_built_by(&text, lean) {
                    others.push(path);
                }
            }
        }
    }
    others.sort();
    Ok(others)
}

/// Whether one of the command lines that a trace of Lake's has starts this program.
fn is_built_by(trace: &str, lean: &Path) -> bool {
    let trace: serde_json::Value = serde_json::from_str(trace).unwrap_or_default();
    let messages = trace.get("log").and_then(serde_json::Value::as_array).into_iter().flatten();
    let program = format!(" {} ", lean.display());
    let is_its_own = |message: &serde_json::Value| {
        message.get("message").and_then(serde_json::Value::as_str).is_some_and(|text| text.contains(&program))
    };
    messages.into_iter().any(is_its_own)
}

/// How many threads are asked for: as many as the environment says, or as there are processors.
fn asked() -> u64 {
    let said = std::env::var(THREADS).ok().and_then(|number| number.trim().parse().ok());
    said.unwrap_or_else(|| processors::share() as u64)
}

/// How many threads a build by slean may have: no more than are asked for, and than the memory that there is lets it.
pub fn threads() -> u64 {
    processes::fitting(asked(), MODULE)
}

/// How many processes a build by stock Lean may have, which starts one for each module.
pub fn processes_of_stock() -> u64 {
    processes::fitting(asked(), PROCESS)
}

/// Where Lake puts what it builds, where the modules are in it, and where the programs are, from the root.
pub const BUILD: &str = ".lake/build";
pub const PROGRAMS: &str = ".lake/build/bin";
pub const MODULES: &str = "lib/lean";

/// The most threads of Lean's: slean builds in one process, as many modules at once as it has threads and memory for.
pub const THREADS: &str = "LEAN_NUM_THREADS";

/// The memory that one more thread may take, in MiB. All of the workspace took 2.2 GB with one and 3.9 GB with four (Dec 28 2026).
const MODULE: u64 = 1_536;

/// What a process of stock Lean's is counted with (Dec 30 2026). With all modules of tests to build, 53 processes took 82 GB at the most and 20 took 45.
pub const PROCESS: u64 = 2_048;

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR10: with programs, a build of everything names each library of the lakefile, and one of some names only those.
    #[test]
    fn everything_is_named_beside_programs() {
        let repo = Repo::find().unwrap();
        let named = |libraries: &[&str], programs: &[&str]| {
            with_programs(&repo, libraries, &programs.iter().copied().collect()).unwrap()
        };
        assert_eq!(named(&["Net"], &["b", "a"]), ["Net", "a", "b"]);
        assert_eq!(named(&["Net"], &[]), ["Net"]);
        // Whether a text that nobody can fetch is here decides about the libraries made from it.
        let by_hand = |only: bool| {
            let modules = crate::modules::load(&repo).unwrap();
            let all =
                generate::made_by_hand(&repo, &crate::tree::Tree::load(&repo).unwrap(), &modules).unwrap();
            if only { generate::made_by_hand_here(&repo).unwrap() } else { all }
        };
        assert_eq!(named(&[], &[]).is_empty(), by_hand(true).is_empty());
        let lakefile: toml::Table =
            std::fs::read_to_string(repo.path("lakefile.toml")).unwrap().parse().unwrap();
        let libraries = lakefile["lean_lib"].as_array().unwrap();
        let every = named(&[], &["a"]);
        let not_here = by_hand(false).difference(&by_hand(true)).count();
        let (apart, libraries): (Vec<&str>, Vec<&str>) = libraries
            .iter()
            .map(|library| library["name"].as_str().unwrap())
            .partition(|name| deps::is_apart(name));
        assert_eq!(every.len(), libraries.len() - not_here + 1);
        for name in libraries {
            assert!(every.iter().any(|own| own == name) || by_hand(false).contains(name), "{name}");
        }
        assert!(!apart.iter().any(|name| every.iter().any(|own| own == name)), "{apart:?}");
    }

    /// spec 003 FR3, spec 005 FR11: what another Lean has built is found by its trace, and so is what nobody says the Lean of;
    /// then nothing of that build stays.
    #[test]
    fn modules_that_another_lean_has_built_are_found() {
        let build = std::env::temp_dir().join(format!("lean-web-traces-{}", std::process::id()));
        let modules = build.join(MODULES);
        std::fs::create_dir_all(modules.join("A")).unwrap();
        let trace = |lean: &str| {
            let command =
                format!(".> LEAN_PATH=/w/.lake/build/lib/lean {lean} /w/lean/A/B.lean -o /w/B.olean --json");
            serde_json::json!({"log": [{"message": command, "level": "trace"}], "depHash": "0"}).to_string()
        };
        let (slean, stock) = ("/t/slean/bin/lean", "/t/lean4/bin/lean");
        for (name, text) in [
            ("A.trace", trace(slean)),
            ("A/B.trace", trace(stock)),
            ("A/C.trace", "{\"log\": []}".to_string()),
            ("A/D.trace", "cut off".to_string()),
            ("A/D.olean", trace(stock)),
        ] {
            std::fs::write(modules.join(name), text).unwrap();
        }
        let found = |lean: &str| -> Vec<String> {
            let others = built_by_others(&build, Path::new(lean)).unwrap();
            others.iter().map(|path| path.strip_prefix(&modules).unwrap().display().to_string()).collect()
        };
        assert_eq!(found(slean), ["A/B.trace", "A/C.trace", "A/D.trace"]);
        assert_eq!(found(stock), ["A/C.trace", "A/D.trace", "A.trace"]);
        assert_eq!(found("/t/slean/bin").len(), 4);
        for name in ["A/B.trace", "A/C.trace", "A/D.trace"] {
            std::fs::remove_file(modules.join(name)).unwrap();
        }
        leave_no_others(&build, Path::new(slean)).unwrap();
        assert!(modules.join("A/D.olean").is_file() && ensure_its_own(&build, Path::new(slean)).is_ok());
        assert!(ensure_its_own(&build, Path::new(stock)).is_err());
        leave_no_others(&build, Path::new(stock)).unwrap();
        assert!(!build.exists() && ensure_its_own(&build, Path::new(stock)).is_ok());
    }
}
