//! The two Leans: the one that `lean-toolchain` pins, slean, which builds, and stock Lean, which checks what is built (spec 003
//! FR3, spec 005 FR11). Stock Lean is an input like the others, so that `external.toml` has its hash.
//!
//! Both say that they are the same version of Lean, of the same commit, and each can be made to run on the other's library by the
//! environment: `lake env` does that. So the programs of both run in an environment of their own, are named by their whole
//! path, and are asked which Lean they are by the files that their process has loaded.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{LazyLock, Mutex, PoisonError};

use anyhow::{Context as _, Result, bail, ensure};
use versions::Versions;

use crate::cli::Verdict;
use crate::large::Held;
use crate::modules::{self, Module};
use crate::processes::{self, Ended, Room, Size};
use crate::repo::{self, Repo};
use crate::tree::{self, Finding, Tree};
use crate::{fetch, generate, lake, large};

/// Where the release is named that builds.
const PINNED: &str = "lean-toolchain";

/// The input of `external.toml` that stock Lean is.
const INPUT: &str = "lean";

/// What stock Lean makes: the programs of `xtask/lean/`, and in `build/` the libraries.
const OUTPUT: &str = "target/stock";
const BUILD: &str = "build";

/// A Lean, by the directory that it is in.
#[derive(Clone, Debug)]
pub struct Toolchain {
    prefix: PathBuf,
}

/// Stock Lean, which checks: every file of it is what `external.toml` pins, and it is another Lean than the one that builds.
pub struct Stock {
    version: String,
    pub toolchain: Toolchain,
    pub identity: Identity,
}

/// What of the environment a program of Lean's gets. Anything else could make it another program than its path says, or have it do
/// something else: `LD_LIBRARY_PATH`, which gives stock Lean's programs slean's library, `LEAN_PATH`, `ELAN_TOOLCHAIN`, a cache
/// of slean's for proofs, and what somebody adds to them tomorrow.
const KEPT: [&str; 7] = ["PATH", "HOME", "TMPDIR", "LANG", "TERM", "NO_COLOR", lake::THREADS];

/// What keeps Lake from taking a module that is built already from somewhere else. By itself it looks into a cache that every
/// Lean on the machine shares.
const NO_CACHE: [(&str, &str); 3] =
    [("LAKE_NO_CACHE", "true"), ("LAKE_ARTIFACT_CACHE", "false"), ("LAKE_CACHE_DIR", "")];

fn is_kept(name: &str) -> bool {
    KEPT.contains(&name)
}

/// The environment for the programs of Lean's.
fn environment() -> Vec<(OsString, OsString)> {
    std::env::vars_os().filter(|(name, _)| is_kept(&name.to_string_lossy())).collect()
}

/// Which Lean a program is.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Identity {
    /// What it says itself, the same for slean and stock Lean.
    says: String,
    program: PathBuf,
    /// How many files its code is in, the program among them, and their hash.
    files: usize,
    hash: String,
}

impl std::fmt::Display for Identity {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let Identity { says, program, files, hash } = self;
        write!(f, "{}: Lean {says}, code in {files} files, sha256:{hash}", program.display())
    }
}

/// What a Lean is asked: its version, and what is in the memory of its process. It imports nothing for that: with `Lean`, stock
/// Lean needs five seconds to answer, and without it less than one.
const WHO: &str = "#eval show IO Unit from do
  IO.println s!\"says\\t{Lean.versionString} {Lean.githash}\"
  IO.print (← IO.FS.readFile \"/proc/self/maps\")
";

impl Toolchain {
    /// The Lean that builds: the one that `lean-toolchain` says, whatever the environment does. elan brings it when it is not
    /// here.
    pub fn pinned(repo: &Repo) -> Result<Toolchain> {
        let named =
            std::fs::read_to_string(repo.path(PINNED)).with_context(|| format!("reading {PINNED}"))?;
        let named = named.trim();
        let mut elan = repo.command("elan");
        elan.env_remove("ELAN_TOOLCHAIN").args(["run", "--install", named, "lean", "--print-prefix"]);
        let prefix = repo::output(&mut elan).with_context(|| format!("asking elan for {named}"))?;
        Toolchain::at(Path::new(prefix.trim()))
    }

    /// The Lean in a directory, whose programs call themselves by its real path.
    fn at(prefix: &Path) -> Result<Toolchain> {
        let prefix = prefix.canonicalize().with_context(|| format!("no {}", prefix.display()))?;
        Ok(Toolchain { prefix })
    }

    pub fn program(&self, name: &str) -> PathBuf {
        self.prefix.join("bin").join(name)
    }

    /// Run a program, one of its own or one that it has compiled, with nothing of what the environment says to another Lean.
    pub fn run(&self, repo: &Repo, program: &Path) -> Command {
        let mut command = repo.command(&program.to_string_lossy());
        command.env_clear().envs(environment()).env("LEAN_SYSROOT", &self.prefix);
        command
    }

    /// Its Lake, which builds from the sources alone, with this many threads.
    pub fn lake(&self, repo: &Repo, threads: u64) -> Command {
        let mut command = self.run(repo, &self.program("lake"));
        command.envs(NO_CACHE).env(lake::THREADS, threads.to_string());
        command
    }

    /// Run one of its programs on the modules in a directory.
    pub fn on(&self, repo: &Repo, program: &Path, modules: &Path) -> Command {
        let mut command = self.run(repo, program);
        command.env("LEAN_PATH", modules);
        command
    }

    /// Which Lean it is: a program and libraries of its own, and an error when its process has loaded any other.
    pub fn identity(&self, repo: &Repo) -> Result<Identity> {
        self.identity_of(&mut self.run(repo, &self.program("lean")))
            .with_context(|| format!("asking {} which Lean it is", self.prefix.display()))
    }

    fn identity_of(&self, lean: &mut Command) -> Result<Identity> {
        let answer = processes::answer(lean.arg("--stdin"), WHO)?;
        let says = answer.lines().find_map(|line| line.strip_prefix("says\t")).map(str::to_string);
        // `00200000-024b9000 r--p 00000000 00:24 534541      /…/bin/lean`
        let paths = answer.lines().filter_map(|line| Some(&line[line.find('/')?..]));
        let loaded: BTreeSet<PathBuf> =
            paths.filter(|path| is_code_of_lean(path)).map(PathBuf::from).collect();
        let says = says.context("it does not say its version")?;
        if let Some(other) = loaded.iter().find(|path| !path.starts_with(&self.prefix)) {
            bail!("it runs with {}", other.display());
        }
        ensure!(loaded.contains(&self.program("lean")), "it does not name its program");
        let mut hashes = String::new();
        for path in &loaded {
            let bytes = std::fs::read(path).with_context(|| format!("reading {}", path.display()))?;
            hashes += &format!("{}\n", fetch::sha256(&bytes));
        }
        let hash = fetch::sha256(hashes.as_bytes())[..16].to_string();
        Ok(Identity { says, program: self.program("lean"), files: loaded.len(), hash })
    }
}

/// Whether a file in the memory of a Lean is code of Lean's: its program, or one of its libraries.
fn is_code_of_lean(path: &str) -> bool {
    let name = path.rsplit('/').next().unwrap_or_default();
    path.ends_with("/bin/lean") || name.ends_with(".so") && path.contains("/lib/lean/")
}

/// Refuse a Lean that is not what `external.toml` pins, file by file. Its directory can be a link to one that is.
fn ensure_pinned(directory: &Path, hash: &str) -> Result<()> {
    let there = directory.canonicalize().with_context(|| format!("no {}", directory.display()))?;
    let (own, files) = fetch::tree_hash(&there)?;
    ensure!(
        own == hash,
        "what stands in stock Lean's place, {}, is another one: {files} files with the hash {own}, and external.toml says \
         {hash}; `cargo xtask fetch lean` brings it",
        directory.display()
    );
    Ok(())
}

/// Refuse two sides that are one Lean: a build would be compared with itself.
pub fn ensure_different(one: &Identity, other: &Identity) -> Result<()> {
    ensure!(one.hash != other.hash, "both sides are built by one Lean:\n  {one}\n  {other}");
    Ok(())
}

/// What stock Lean has built from the sources: what judges the theorems looks at that, and at nothing that slean has written
/// (spec 005 FR11).
pub struct Built {
    pub stock: Stock,
    /// Where the modules are.
    pub directory: PathBuf,
    /// Those of the libraries that were asked for.
    pub modules: Vec<Module>,
}

impl Stock {
    /// Stock Lean, after a look at every file of it: whatever stands in its place says that it is stock Lean (spec 005 FR11). That
    /// takes some seconds, and is done once in a run of `xtask`.
    pub fn find(repo: &Repo) -> Result<Stock> {
        static LOOKED_AT: LazyLock<Mutex<Vec<(PathBuf, String, Identity)>>> = LazyLock::new(Mutex::default);
        let versions = Versions::load(&repo.root)?;
        let set = versions.set(versions::DEFAULT_SET)?;
        let version = set.version(INPUT)?.to_string();
        let directory = set.directory(INPUT)?;
        let (.., pin) =
            set.picks().find(|(input, ..)| *input == INPUT).context("external.toml pins no Lean")?;
        let toolchain = Toolchain::at(&directory.join(format!("release/lean-{version}-linux")))?;
        let mut looked_at = LOOKED_AT.lock().unwrap_or_else(PoisonError::into_inner);
        let known =
            looked_at.iter().find(|(prefix, hash, _)| *prefix == toolchain.prefix && *hash == pin.hash);
        if let Some((.., identity)) = known {
            return Ok(Stock { version, toolchain, identity: identity.clone() });
        }
        ensure_pinned(&directory, &pin.hash)?;
        let identity = toolchain.identity(repo)?;
        ensure_different(&Toolchain::pinned(repo)?.identity(repo)?, &identity)?;
        looked_at.push((toolchain.prefix.clone(), pin.hash.clone(), identity.clone()));
        Ok(Stock { version, toolchain, identity })
    }

    /// Run a program on the modules in a directory.
    pub fn command(&self, repo: &Repo, program: &Path, modules: &Path) -> Command {
        self.toolchain.on(repo, program, modules)
    }

    pub fn program(&self, name: &str) -> PathBuf {
        self.toolchain.program(name)
    }

    /// A program of `xtask/lean/`, compiled now if it has changed: what judges the theorems is not built by slean either.
    pub fn compiled(&self, repo: &Repo, name: &str) -> Result<PathBuf> {
        let source = repo.path("xtask/lean").join(format!("{name}.lean"));
        let text =
            std::fs::read_to_string(&source).with_context(|| format!("reading {}", source.display()))?;
        self.compiled_from(repo, name, &text)
    }

    /// The same for one with this text, as another commit has it.
    pub fn compiled_from(&self, repo: &Repo, name: &str, text: &str) -> Result<PathBuf> {
        let directory = repo.path(OUTPUT);
        std::fs::create_dir_all(&directory).with_context(|| format!("creating {}", directory.display()))?;
        // Its name says what it is made of and by which Lean, so that no other one is ever taken for it: a program that slean has
        // compiled in stock Lean's place would go on judging after stock Lean is there again.
        let made_of = format!("Lean {} {} {}\n{text}", self.version, self.identity.hash, OPTIONS.join(" "));
        let program = directory.join(format!("{name}-{}", &fetch::sha256(made_of.as_bytes())[..16]));
        // Two threads that want the same one would write to one file.
        static ONE_AT_A_TIME: Mutex<()> = Mutex::new(());
        let _one = ONE_AT_A_TIME.lock().unwrap_or_else(PoisonError::into_inner);
        if program.is_file() {
            return Ok(program);
        }
        let made = directory.join(format!("making-{name}-{}", std::process::id()));
        let (code, source) = (made.with_extension("c"), made.with_extension("lean"));
        std::fs::write(&source, text).with_context(|| format!("writing {}", source.display()))?;
        let run = |program: &str| self.toolchain.run(repo, &self.program(program));
        repo::output(run("lean").args(OPTIONS).arg(&source).arg("-c").arg(&code))?;
        repo::output(run("leanc").args(["-O3", "-DNDEBUG", "-o"]).arg(&made).arg(&code))?;
        for file in [&code, &source] {
            std::fs::remove_file(file).with_context(|| format!("removing {}", file.display()))?;
        }
        // The one that it takes the place of has 130 MB.
        for entry in
            std::fs::read_dir(&directory).with_context(|| format!("reading {}", directory.display()))?
        {
            let entry = entry?;
            // Another process can have made the same one just now, and run it.
            if entry.file_name().to_string_lossy().starts_with(&format!("{name}-")) && entry.path() != program
            {
                std::fs::remove_file(entry.path())
                    .with_context(|| format!("removing {}", entry.path().display()))?;
            }
        }
        std::fs::rename(&made, &program).with_context(|| format!("creating {}", program.display()))?;
        Ok(program)
    }

    /// Build libraries, or all of them without one, from their sources in a place of its own; whether they do.
    pub fn build(&self, repo: &Repo, libraries: &[&str], threads: u64, times: Times) -> Result<bool> {
        let build = format!("{OUTPUT}/{BUILD}");
        let lakefile =
            std::fs::read_to_string(repo.path("lakefile.toml")).context("reading lakefile.toml")?;
        let own = repo.path(OUTPUT).join("lakefile.toml");
        lake::leave_no_others(&repo.path(&build), &self.program("lean"))?;
        std::fs::create_dir_all(repo.path(OUTPUT)).with_context(|| format!("creating {OUTPUT}"))?;
        // Before every table, where the keys of the whole package are. Another process can be reading it, and it is the same for both.
        let text = format!("buildDir = \"{build}\"\n{lakefile}");
        if !std::fs::read_to_string(&own).is_ok_and(|there| there == text) {
            std::fs::write(&own, text).with_context(|| format!("writing {}", own.display()))?;
        }
        let mut command = self.toolchain.lake(repo, threads);
        command
            .arg("--file")
            .arg(&own)
            .args(["build", "--quiet", "--wfail"])
            .args(lake::or_all(repo, libraries)?);
        let (is_built, took) = processes::watch_modules(&self.program("lean"), || repo::run(&mut command));
        if !is_built? {
            println!("stock Lean {} does not build them", self.version);
            return Ok(false);
        }
        lake::ensure_its_own(&repo.path(&build), &self.program("lean"))?;
        let modules = repo.path(&build).join(lake::MODULES);
        let alone = |module: &str| self.build_alone(repo, &repo.path(&build), module);
        let alone: Option<&large::Alone> = (times == Times::Now).then_some(&alone);
        Ok(is_right(large::hold(repo, &modules, libraries, &took, alone)?, times))
    }

    /// Build a module that is built already once more, by itself and into nothing that stays, as Lake has built it; what that takes.
    fn build_alone(&self, repo: &Repo, build: &Path, module: &str) -> Result<Size> {
        let source = modules::load(repo)?.into_iter().find(|own| own.name == module);
        let source = source.with_context(|| format!("no module {module}"))?.path;
        // How Lake has set it up: its name, its imports with their files, and its options.
        let setup = build.join("ir").join(module.replace('.', "/")).with_extension("setup.json");
        let place = repo.path(OUTPUT).join("alone");
        let made = place.join(std::process::id().to_string());
        std::fs::create_dir_all(&made).with_context(|| format!("creating {}", made.display()))?;
        let mut command = self.toolchain.on(repo, &self.program("lean"), &build.join(lake::MODULES));
        command.arg(repo.path(&source));
        for (option, ending) in [("-o", "olean"), ("-i", "ilean"), ("-c", "c")] {
            command.arg(option).arg(made.join("module").with_extension(ending));
        }
        command.arg("--setup").arg(setup);
        let done = processes::one(module, command, &place);
        let _ = std::fs::remove_dir_all(&made);
        done
    }

    /// Have stock Lean take the source of each of these modules, set up as Lake has set it up for a build in this directory.
    fn try_each(&self, repo: &Repo, modules: &[Module], build: &Path, place: &Path) -> Result<Vec<Ended>> {
        let made = place.join("made");
        std::fs::create_dir_all(&made).with_context(|| format!("creating {}", made.display()))?;
        let sources: BTreeMap<&str, &str> =
            modules.iter().map(|module| (module.name.as_str(), module.path.as_str())).collect();
        let command = |module: &str| {
            let mut command = self.toolchain.on(repo, &self.program("lean"), &build.join(lake::MODULES));
            command.arg(repo.path(sources[module]));
            command.arg("-o").arg(made.join(format!("{module}.olean")));
            // A warning fails a build, as in a landing; and what one command took is said when it is long.
            command
                .arg("-DwarningAsError=true")
                .arg("-Dtrace.profiler=true")
                .arg(format!("-Dtrace.profiler.threshold={}", COMMAND_LONGEST * 1_000));
            // Each message a line of JSON with its place.
            command.arg("--json");
            command
                .arg("--setup")
                .arg(build.join("ir").join(module.replace('.', "/")).with_extension("setup.json"));
            command
        };
        let names = modules.iter().map(|module| module.name.clone()).collect();
        let done = processes::each(names, Room::here(lake::PROCESS), place, command);
        let _ = std::fs::remove_dir_all(&made);
        done
    }

    /// The same, on Lean generated just now.
    fn build_generated(&self, repo: &Repo, libraries: &[&str]) -> Result<Verdict> {
        if generate::write_for(repo, libraries)? == Verdict::Fail {
            return Ok(Verdict::Fail);
        }
        Ok(Verdict::pass_if(self.build(repo, libraries, lake::processes_of_stock(), Times::Later)?))
    }
}

/// When a module that took too long beside others is measured by itself.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Times {
    /// Once all are built.
    Now,
    /// By whoever asks for that later (`build --times`): a landing has other things to do until everything else is over, and refuses at once what no busy machine explains.
    Later,
    /// The same, where that is the next step, as in the cycle: what takes too much is found there, and everything is built.
    AtTheEnd,
}

/// Whether a build was right by what its modules took. What is only too slow or too large is built, and others can go on with it: on Jan 2 2027 one module of 407 s was why a whole cycle said nothing of stock Lean, for the axioms, the replay and eleven other steps waited for a build that had "failed".
fn is_right(held: Held, times: Times) -> bool {
    let Held { mut wrong, later } = held;
    later.iter().for_each(|line| println!("{line}"));
    if times == Times::AtTheEnd {
        wrong.iter().for_each(|own| println!("{}{own}", large::TO_BE_MEASURED));
        return true;
    }
    wrong.is_empty() || tree::report("memory", &mut wrong) == Verdict::Pass
}

/// `cargo xtask build --stock`: stock Lean builds these libraries, or all of them without one, from their sources, and says which
/// Lean it is. What it has built before and is up to date stays, unless everything is asked for from nothing.
pub fn build(repo: &Repo, libraries: &[&str], from_nothing: bool, times: Times) -> Result<Verdict> {
    let stock = Stock::find(repo)?;
    println!("stock Lean: {}", stock.identity);
    let build = repo.path(OUTPUT).join(BUILD);
    if from_nothing && build.exists() {
        std::fs::remove_dir_all(&build).with_context(|| format!("removing {}", build.display()))?;
    }
    if generate::write_for(repo, libraries)? == Verdict::Fail {
        return Ok(Verdict::Fail);
    }
    Ok(Verdict::pass_if(stock.build(repo, libraries, lake::processes_of_stock(), times)?))
}

/// What stock Lean says sooner than a landing does, in the log of `build --stock --changed` and of `pre-push`: how long the slowest modules took it.
const NAMED: usize = 5;

/// Beside how many seconds of a processor a module is named that somebody has changed.
const WORTH_NAMING: u64 = 20;

/// `cargo xtask build --stock --changed <rev>`: stock Lean takes the sources of the modules that differ from a commit, each by itself, on what slean has built of the modules that they import. Nothing of it
/// stays, and it judges nothing: a landing has stock Lean build them on its own modules. But what stock Lean refuses, such as a proof for which it has no more time, is known before a hand-off: of 40 landings of Jan 1
/// 2027 three failed by that, each with the work of others.
pub fn try_changed(repo: &Repo, base: &str) -> Result<Verdict> {
    let stock = Stock::find(repo)?;
    let changed: BTreeSet<String> = crate::gates::changed(repo, base)?.into_iter().collect();
    let modules: Vec<Module> =
        modules::present(repo)?.into_iter().filter(|module| changed.contains(&module.path)).collect();
    if modules.is_empty() {
        println!("no module is another one than at {base}");
        return Ok(Verdict::Pass);
    }
    let names: BTreeSet<String> = modules.iter().map(|module| module.name.clone()).collect();
    if lake::build_modules(repo, &names)? == Verdict::Fail {
        return Ok(Verdict::Fail);
    }
    println!("stock Lean: {}", stock.identity);
    let place = repo.path(OUTPUT).join("changed");
    let done = stock.try_each(repo, &modules, &repo.path(lake::BUILD), &place)?;
    let sizes: Vec<(&str, Size)> =
        done.iter().filter_map(|end| Some((end.job.as_str(), end.size?))).collect();
    let large = large::too_large(repo, &sizes)?;
    large.iter().for_each(|own| println!("{own}"));
    Ok(Verdict::pass_if(tell(&done) && large.is_empty()))
}

/// How long one command may take stock Lean in a module that changes, in seconds: a `#guard` or a `decide` that takes longer is in every build of it, and has compiled code ask for it instead (Jan 1 2027:
/// `Web.CssCascadeTest` took 298 s by its tests).
const COMMAND_LONGEST: u64 = 20;

/// The commands of a module that took stock Lean long, by what its profiler says of them: a message as a line of JSON, whose `data` is `[Elab.command] [25.1] ✅️ #guard …`, at its `fileName` and `pos`.
fn long_commands(output: &str) -> Vec<(f64, String)> {
    let mut found = Vec::new();
    for line in output.lines().filter(|line| line.starts_with('{')) {
        let Ok(message) = serde_json::from_str::<serde_json::Value>(line) else { continue };
        let data = message["data"].as_str().unwrap_or_default();
        let Some(rest) = data.strip_prefix("[Elab.command] [") else { continue };
        let Some((seconds, command)) = rest.split_once("] ") else { continue };
        let Ok(seconds) = seconds.parse::<f64>() else { continue };
        let (file, line) = (message["fileName"].as_str().unwrap_or_default(), &message["pos"]["line"]);
        let command =
            command.trim_start_matches(['✅', '\u{fe0f}', '❌', ' ']).chars().take(80).collect::<String>();
        found.push((seconds, format!("{file}:{line}: {command}")));
    }
    found
}

/// Say what stock Lean refuses, what took it long, and which commands of a module took it longer than one may. Whether it takes all of them, and no command is so long.
fn tell(done: &[Ended]) -> bool {
    for end in done {
        if let Err(why) = &end.result {
            println!("{}: stock Lean does not build it, and no landing takes it:\n{why}", end.job);
        }
    }
    let long: Vec<(f64, String)> =
        done.iter().flat_map(|end| long_commands(end.result.as_ref().unwrap_or_else(|why| why))).collect();
    // By the path from the checkout, as everything else says where something is.
    let root =
        format!("{}/", std::env::current_dir().map(|own| own.display().to_string()).unwrap_or_default());
    let long: Vec<(f64, String)> = long
        .into_iter()
        .map(|(seconds, command)| (seconds, command.strip_prefix(&root).unwrap_or(&command).to_string()))
        .collect();
    for (seconds, command) in &long {
        println!(
            "{command} takes stock Lean {seconds:.0} s, and one command may take {COMMAND_LONGEST}: have the compiled program of the tests ask for it, or ask for less (spec 003 FR17)"
        );
    }
    let mut slow: Vec<(u64, &str)> =
        done.iter().filter_map(|end| Some((end.size?.milliseconds / 1_000, end.job.as_str()))).collect();
    slow.sort_by(|one, other| other.cmp(one));
    for (seconds, module) in slow.iter().filter(|(seconds, _)| *seconds >= WORTH_NAMING).take(NAMED) {
        println!(
            "{module} takes stock Lean {seconds} s of a processor, and every landing that reaches it as long (spec 003 FR17)"
        );
    }
    let refused = done.iter().filter(|end| end.result.is_err()).count();
    println!(
        "{} of {} changed modules are built by stock Lean, on what slean has built of the others",
        done.len() - refused,
        done.len()
    );
    refused == 0 && long.is_empty()
}

/// `cargo xtask build --times`: measure by themselves the modules of these libraries that took too long beside others when stock Lean built them, and nobody has measured since. Nothing is built that stays.
pub fn measure(repo: &Repo, libraries: &[&str]) -> Result<Verdict> {
    let stock = Stock::find(repo)?;
    let build = repo.path(OUTPUT).join(BUILD);
    let alone = |module: &str| stock.build_alone(repo, &build, module);
    let mut held = large::hold(repo, &directory(repo), libraries, &BTreeMap::new(), Some(&alone))?;
    Ok(tree::report("times", &mut held.wrong))
}

/// Where the modules are that stock Lean builds.
pub fn directory(repo: &Repo) -> PathBuf {
    repo.path(OUTPUT).join(BUILD).join(lake::MODULES)
}

/// What slean has built of these libraries, for whoever only wants to know soon what stock Lean would say.
pub fn built_by_slean(repo: &Repo, libraries: &[&str]) -> Result<Built> {
    let stock = Stock::find(repo)?;
    let modules = modules::after(repo, |repo| lake::build_libraries(repo, libraries))?;
    let modules = asked(modules, libraries);
    Ok(Built { stock, directory: repo.path(lake::BUILD).join(lake::MODULES), modules })
}

/// The modules that a build of these libraries has: one of everything, which is asked for without one, has none of a library that is built by its name only.
fn asked(mut modules: Vec<Module>, libraries: &[&str]) -> Vec<Module> {
    if libraries.is_empty() {
        return modules::of_a_whole_build(modules);
    }
    modules.retain(|module| libraries.contains(&module.library()));
    modules
}

/// Have stock Lean build these libraries, or all of them without one, and say what it has built.
pub fn built(repo: &Repo, libraries: &[&str]) -> Result<Built> {
    let stock = Stock::find(repo)?;
    // Whoever looks at what is built is no judge of how long that took: `build --stock` says it, or `--times`.
    let modules = modules::after(repo, |repo| stock.build_generated(repo, libraries))?;
    Ok(Built { stock, directory: directory(repo), modules: asked(modules, libraries) })
}

/// How the programs of `xtask/lean/` are compiled: as the lakefile has it for the libraries.
const OPTIONS: [&str; 3] = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"];

/// The version of Lean that a toolchain is of: `4.37.1` for `vjeux/slean:v4.37.1-slean.1.27.0`, and for
/// `leanprover/lean4:v4.37.1`.
pub fn lean_of(toolchain: &str) -> Option<&str> {
    let (_, version) = toolchain.trim().split_once(":v")?;
    let version = version.split_once("-slean.").map_or(version, |(lean, _)| lean);
    let is_number = |part: &str| !part.is_empty() && part.bytes().all(|byte| byte.is_ascii_digit());
    (version.split('.').count() == 3 && version.split('.').all(is_number)).then_some(version)
}

/// What builds and what checks are of one version of Lean, in every version set (spec 003 FR3).
pub fn check_version(tree: &Tree, versions: &Versions) -> Result<Vec<Finding>> {
    let toolchain = tree.files.get(PINNED).map_or("", |text| text.trim());
    let Some(builds) = lean_of(toolchain) else {
        return Ok(vec![Finding::new(
            PINNED,
            0,
            format!("`{toolchain}` is no release of Lean (spec 003 FR3)"),
        )]);
    };
    let mut findings = Vec::new();
    for set in versions.sets() {
        let checks = set.version(INPUT)?;
        if checks != builds {
            let message = format!(
                "builds with Lean {builds}, and [{}] of versions.toml checks with Lean {checks}: both move together (spec 003 FR3)",
                set.name
            );
            findings.push(Finding::new(PINNED, 0, message));
        }
    }
    Ok(findings)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 003 FR17, spec 004 FR10: what a module took refuses the build where somebody measures it now, and in a landing what no busy machine explains. Where a later step does that, the build has gone well, and says what it has seen: everything was built, and the others have to run on it.
    #[test]
    fn a_slow_module_stops_no_other_check() {
        let held = || Held { wrong: vec![tree::Finding::new("A.B", 0, "took 407 s")], later: vec![] };
        assert_eq!(
            [Times::Now, Times::Later, Times::AtTheEnd].map(|times| is_right(held(), times)),
            [false, false, true]
        );
        let fine = || Held { wrong: vec![], later: vec!["A.C took 200 s".to_string()] };
        assert!([Times::Now, Times::Later, Times::AtTheEnd].iter().all(|times| is_right(fine(), *times)));
    }

    /// spec 003 FR3: the toolchain that builds is a release and says which version of Lean it is, and what checks is of the
    /// same one in every version set.
    #[test]
    fn what_builds_and_what_checks_are_one_version() {
        for (toolchain, version) in [
            ("vjeux/slean:v4.37.1-slean.1.27.0\n", Some("4.37.1")),
            ("leanprover/lean4:v4.38.0", Some("4.38.0")),
            ("leanprover/lean4:v4.38.0-rc1", None),
            ("vjeux/slean:v4.37-slean.1.27.0", None),
            ("leanprover/lean4:nightly-2026-12-28", None),
            ("stable", None),
        ] {
            assert_eq!(lean_of(toolchain), version, "{toolchain}");
        }
        let version = |version: &str| {
            format!(
                "[lean.versions.\"{version}\"]\nfiles = {{ x = \"https://example.com/x\" }}\nhash = \"sha256:{}\"\n\
                 license = \"MIT\"\n",
                "0".repeat(64)
            )
        };
        let external = "[lean]\ntitle = \"x\"\nused-by = [\"replay\"]\nlatest = { fixed = \"it is one\" }\n"
            .to_string()
            + &version("4.37.1")
            + &version("4.36.0");
        let (latest, old) = ("[latest]\nlean = \"4.37.1\"\n", "[old]\nlean = \"4.36.0\"\n");
        let versions = |sets: &[&str]| Versions::parse(Path::new("."), &external, &sets.concat()).unwrap();
        let found = |toolchain: &str, versions: &Versions| {
            let tree = Tree {
                files: [("lean-toolchain".to_string(), toolchain.to_string())].into(),
                ..Tree::default()
            };
            let findings = check_version(&tree, versions).unwrap();
            findings.iter().map(Finding::to_string).collect::<Vec<_>>()
        };
        let slean = "vjeux/slean:v4.37.1-slean.1.27.0\n";
        assert_eq!(found(slean, &versions(&[latest])), Vec::<String>::new());
        let both = found(slean, &versions(&[latest, old]));
        assert!(
            matches!(&both[..], [other] if other.contains("[old]") && other.contains("4.36.0")),
            "{both:?}"
        );
        assert_eq!(found("stable\n", &versions(&[latest])).len(), 1);
    }

    /// spec 005 FR11: a program that judges theorems is compiled when it has changed, and only then; and what the environment
    /// says of another Lean does not reach it.
    #[test]
    fn programs_are_compiled_when_they_change() {
        let stock = Stock::find(&Repo::find().unwrap()).unwrap();
        let root = std::env::temp_dir().join(format!("lean-web-compiled-{}", std::process::id()));
        let repo = Repo { root };
        std::fs::create_dir_all(repo.path("xtask/lean")).unwrap();
        let compiled = |text: &str| {
            let source = format!("def main : IO Unit := IO.println \"{text}\"\n");
            std::fs::write(repo.path("xtask/lean/Say.lean"), source).unwrap();
            let program = stock.compiled(&repo, "Say").unwrap();
            let made = std::fs::metadata(&program).unwrap().modified().unwrap();
            (repo::output(&mut Command::new(&program)).unwrap(), program, made)
        };
        let (one, again, other) = (compiled("one"), compiled("one"), compiled("other"));
        let left = std::fs::read_dir(repo.path(OUTPUT)).unwrap().count();
        // One that another Lean has compiled, of the same version and from the same text, is not taken.
        let identity = Identity { hash: "of another one".to_string(), ..stock.identity.clone() };
        let of_another =
            Stock { version: stock.version.clone(), toolchain: stock.toolchain.clone(), identity };
        let theirs = of_another.compiled(&repo, "Say").unwrap();
        std::fs::remove_dir_all(&repo.root).unwrap();
        assert_eq!(one, again);
        assert_eq!((one.0.as_str(), other.0.as_str(), left), ("one\n", "other\n", 1));
        assert_ne!(theirs, other.1);
        for (name, expected) in [
            ("LEAN_PATH", false),
            ("LEAN_SYSROOT", false),
            ("LAKE_HOME", false),
            ("LD_LIBRARY_PATH", false),
            ("ELAN_TOOLCHAIN", false),
            ("LEAN_NUM_THREADS", true),
            ("PATH", true),
        ] {
            assert_eq!(is_kept(name), expected, "{name}");
        }
    }

    /// spec 003 FR17: a command that took stock Lean longer than one may is named with its place, by what the profiler says of it, and nothing else is.
    #[test]
    fn a_long_command_is_named() {
        let output = r#"{"caption":"","data":"[Elab.command] [25.354007] ✅️ #guard fib 29 == 514229","endPos":{"column":23,"line":6},"fileName":"Slow4.lean","isSilent":false,"keepFullRange":false,"kind":"trace","pos":{"column":0,"line":6},"severity":"information"}
import took 78.5ms
{"data":"[Elab.command] [x] no","fileName":"A.lean","pos":{"line":2}}
{"data":"an error","fileName":"A.lean","pos":{"line":3}}
"#;
        assert_eq!(long_commands(output), [(25.354007, "Slow4.lean:6: #guard fib 29 == 514229".to_string())]);
        assert!(long_commands("cumulative profiling times:\n").is_empty());
    }

    /// spec 004 FR10, spec 005 FR11: before a hand-off stock Lean takes each module that has changed, set up as Lake sets it up, and says what it refuses: a proof, a warning, or one for which it has no more time.
    #[test]
    fn what_has_changed_is_tried_by_stock_lean() {
        let repo = Repo::find().unwrap();
        let stock = Stock::find(&repo).unwrap();
        let place = std::env::temp_dir().join(format!("lean-web-changed-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&place);
        let build = place.join("build");
        std::fs::create_dir_all(build.join("ir")).unwrap();
        std::fs::create_dir_all(build.join(lake::MODULES)).unwrap();
        let texts = [
            ("Right", "theorem right : 1 + 1 = 2 := rfl\n"),
            ("Wrong", "theorem wrong : 1 + 1 = 3 := rfl\n"),
            ("Warns", "theorem warns : 1 + 1 = 3 := sorry\n"),
            (
                "Slow",
                "set_option maxHeartbeats 1 in\ntheorem slow : ((List.range 300).map (· + 1)).length = 300 := by simp\n",
            ),
        ];
        let modules = texts.map(|(name, text)| {
            let source = place.join(format!("{name}.lean"));
            std::fs::write(&source, text).unwrap();
            let setup = format!("{{\"plugins\": [], \"package\": \"x\", \"options\": {{}}, \"name\": \"{name}\", \"isModule\": false, \"importArts\": {{}}, \"dynlibs\": []}}");
            std::fs::write(build.join("ir").join(format!("{name}.setup.json")), setup).unwrap();
            Module { path: source.to_str().unwrap().to_string(), name: name.to_string(), text: text.to_string() }
        });
        let done = stock.try_each(&repo, &modules, &build, &place.join("tried")).unwrap();
        let why = |name: &str| {
            done.iter().find(|end| end.job == name).unwrap().result.clone().err().unwrap_or_default()
        };
        assert_eq!(why("Right"), "");
        for (name, says) in [("Wrong", "3"), ("Warns", "sorry"), ("Slow", "heartbeats")] {
            assert!(why(name).contains(says), "{name}: {}", why(name));
        }
        assert!(
            !tell(&done) && tell(&done.iter().filter(|end| end.job == "Right").cloned().collect::<Vec<_>>())
        );
        std::fs::remove_dir_all(&place).unwrap();
    }

    /// spec 005 FR11: what judges is stock Lean, file by file as it is pinned. slean in its place says the same version, and is
    /// refused before anything is judged, and so is a stock Lean in which one file is another one.
    #[test]
    fn another_lean_in_its_place_is_refused() {
        let own = Repo::find().unwrap();
        let repo = Repo { root: std::env::temp_dir().join(format!("lean-web-place-{}", std::process::id())) };
        let _ = std::fs::remove_dir_all(&repo.root);
        std::fs::create_dir_all(&repo.root).unwrap();
        let why = |release: &dyn Fn(&Path), hash: Option<&str>| {
            let version = Stock::find(&own).unwrap().version;
            let place = repo.path("external").join(INPUT).join(&version).join("release");
            let _ = std::fs::remove_dir_all(&place);
            std::fs::create_dir_all(&place).unwrap();
            release(&place.join(format!("lean-{version}-linux")));
            let pins = Versions::load(&own.root).unwrap();
            let set = pins.set(versions::DEFAULT_SET).unwrap();
            let pinned = set.picks().find(|(input, ..)| *input == INPUT).unwrap().2.hash.clone();
            let hash = hash.unwrap_or(&pinned);
            // What is beside it says that it is the pinned one.
            let version_is = repo.path("external").join(INPUT).join(&version);
            std::fs::write(versions::stamp_path(&version_is), hash).unwrap();
            let external = format!(
                "[lean]\ntitle = \"x\"\nused-by = [\"replay\"]\nlatest = {{ fixed = \"it is one\" }}\n[lean.versions.\"{version}\"]\n\
                 files = {{ x = \"https://example.com/x\" }}\nhash = \"{hash}\"\nlicense = \"MIT\"\n"
            );
            std::fs::write(repo.path("external.toml"), external).unwrap();
            std::fs::write(repo.path("versions.toml"), format!("[latest]\nlean = \"{version}\"\n")).unwrap();
            Stock::find(&repo).map(|stock| stock.version).unwrap_err().to_string()
        };
        let slean = Toolchain::pinned(&own).unwrap().prefix;
        let linked = why(&|release| std::os::unix::fs::symlink(&slean, release).unwrap(), None);
        assert!(linked.contains("is another one: 1 files"), "{linked}");
        // A file more, or another one, in what is otherwise as it was pinned.
        let write = |release: &Path, text: &str| {
            std::fs::create_dir_all(release.join("bin")).unwrap();
            std::fs::write(release.join("bin/lean"), text).unwrap();
        };
        write(&repo.path("pinned/release").join("lean-x-linux"), "one");
        let (hash, _) = fetch::tree_hash(&repo.path("pinned")).unwrap();
        let changed = why(&|release| write(release, "two"), Some(&hash));
        assert!(changed.contains("is another one: 1 files"), "{changed}");
        std::fs::remove_dir_all(&repo.root).unwrap();
    }

    /// spec 005 FR11: a Lean says by the files that its process has loaded which one it is. slean and stock Lean call themselves the
    /// same, and are told apart, and stock Lean's program on slean's library is refused.
    #[test]
    fn a_lean_says_which_one_it_is() {
        let repo = Repo::find().unwrap();
        let (slean, stock) = (Toolchain::pinned(&repo).unwrap(), Stock::find(&repo).unwrap().toolchain);
        let (one, other) = (slean.identity(&repo).unwrap(), stock.identity(&repo).unwrap());
        assert!(one.says == other.says && one.says.starts_with("4."), "{one}\n{other}");
        assert!(ensure_different(&one, &other).is_ok() && ensure_different(&one, &one).is_err());
        let library = ["lib/lean", "lib"].map(|directory| slean.prefix.join(directory).display().to_string());
        let mut mixed = stock.run(&repo, &stock.program("lean"));
        let why = stock.identity_of(mixed.env("LD_LIBRARY_PATH", library.join(":"))).unwrap_err().to_string();
        assert!(why.contains("it runs with") && why.contains(&*slean.prefix.to_string_lossy()), "{why}");
    }

    /// spec 005 FR11: what the environment says to a Lean changes neither of the two: not what `lake env` gives to a program, and
    /// not `ELAN_TOOLCHAIN`. The test above runs again in both.
    #[test]
    fn the_environment_makes_no_lean_another_one() {
        let repo = Repo::find().unwrap();
        let slean = Toolchain::pinned(&repo).unwrap();
        // As anybody calls it, by elan.
        let of_lake = repo::output(repo.command("lake").args(["env", "env"])).unwrap();
        let of_lake: Vec<(&str, &str)> = of_lake.lines().filter_map(|line| line.split_once('=')).collect();
        let has = |name: &str| {
            of_lake.iter().any(|(is, value)| *is == name && value.contains(&*slean.prefix.to_string_lossy()))
        };
        assert!(has("LD_LIBRARY_PATH") && has("LEAN_SYSROOT"), "{of_lake:#?}");
        let version = Stock::find(&repo).unwrap().version;
        for environment in [of_lake, vec![("ELAN_TOOLCHAIN", &*format!("leanprover/lean4:v{version}"))]] {
            let mut again = Command::new(std::env::current_exe().unwrap());
            again.args(["--exact", "stock::tests::a_lean_says_which_one_it_is"]).envs(environment);
            let said = repo::output(&mut again).unwrap();
            assert!(said.contains("1 passed"), "{said}");
        }
    }
}
