//! `cargo xtask replay`: every module's declarations checked again by stock Lean's kernel, with its `leanchecker`, from the files
//! that stock Lean has built from the sources (spec 005 FR3, FR11). What that adds to the build: `lean` writes a declaration
//! that its kernel has not seen when a source tells it to. What slean has built is not looked at (spec 005 DEC-7).
//!
//! Each module gets a process of its own. `leanchecker` can take them all, and then checks as many at once
//! as there are processors, each with its own copy of the libraries it imports: gigabytes that separate
//! processes share. A process also says which module needs how much, and which one was killed.
//!
//! In a landing it goes on beside the build that it looks at (`--while`), since the last modules of a build can take minutes in which most processors have nothing to do. A module is replayed as soon as
//! stock Lean has written it, and with it all that it imports; and those that the build will leave alone, by the times of their files, from the first second on. When the build is over, each one is replayed that was not
//! yet, and once more each one of whose files any was written since its replay began: what is accepted is what is in the files at the end.
//!
//! And in a landing none is replayed again that an earlier landing on this machine has replayed from the same files (`Known`): half of the modules that a landing reaches are such, and `leanchecker` would read the
//! same bytes and say the same. The landing says how many, and since when. The cycle replays every module, whatever is known.

use std::collections::{BTreeMap, BTreeSet};
use std::hash::{DefaultHasher, Hash as _, Hasher as _};
use std::os::unix::process::parent_id;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::SystemTime;

use anyhow::{Context as _, Result, bail, ensure};
use serde::{Deserialize, Serialize};

use crate::cli::{Args, Verdict};
use crate::large::Held;
use crate::modules::{self, Module};
use crate::processes::{self, Ended, Room, Size, Source};
use crate::repo::Repo;
use crate::stock::{self, Built, Stock};
use crate::{answers, clock, deps, fetch, large, lean, steps, suites, text, tree};

/// How many of the largest processes are named.
const NAMED: usize = 5;

/// What a module is counted with that was not replayed here yet, in MiB: the kernel takes no more for nearly all of them.
const UNSEEN: u64 = 2_048;

pub fn replay(repo: &Repo, args: &Args) -> Result<Verdict> {
    let named = &args.positional;
    ensure!(
        !args.flag("times-later")
            || args.value("while").is_none() && !args.flag("text") && !args.flag("times"),
        "`--times-later` is for a replay that measures at its end: `--while` leaves that to others, and `--text` measures nothing"
    );
    if args.flag("text") {
        let Some((built, names)) = chosen(repo, named, args.flag("if-present"))? else {
            return Ok(Verdict::Pass);
        };
        let modules: Vec<Module> =
            built.modules.iter().filter(|m| names.contains(&m.name)).cloned().collect();
        return text::check(repo, &built, &modules, !named.is_empty());
    }
    let refused = match args.value("while") {
        _ if args.flag("times") => times(repo)?,
        Some(word) => beside(repo, named, &repo.path(word))?,
        None => check(repo, named, args.flag("if-present"), args.flag("times-later"))?,
    };
    std::fs::create_dir_all(repo.path(LOGS)).with_context(|| format!("creating {LOGS}"))?;
    std::fs::write(repo.path(REFUSED), refused.join("\n")).with_context(|| format!("writing {REFUSED}"))?;
    Ok(Verdict::pass_if(refused.is_empty()))
}

/// The modules that the last run has refused, one in each line, for whoever has started it as a process of its own.
const REFUSED: &str = "target/replay/refused.txt";

pub fn last_refused(repo: &Repo) -> Result<Vec<String>> {
    let text = std::fs::read_to_string(repo.path(REFUSED)).with_context(|| format!("reading {REFUSED}"))?;
    Ok(text.lines().map(str::to_string).collect())
}

/// Replay what is named, modules or whole libraries, or everything without a name; the modules that were refused.
/// A name that is none is an error, unless `if_present` says to leave it out: another commit may not have it yet. With `later` somebody else measures by themselves those that took too long beside others (`times`).
fn check(repo: &Repo, named: &[String], if_present: bool, later: bool) -> Result<Vec<String>> {
    match chosen(repo, named, if_present)? {
        Some((built, names)) => again(repo, &built, names, later),
        None => Ok(Vec::new()),
    }
}

/// Replay these modules, or all that there are, while stock Lean builds them in another process, whose end is said in a file; those that were refused.
fn beside(repo: &Repo, named: &[String], word: &Path) -> Result<Vec<String>> {
    let directory = stock::directory(repo);
    let sources = modules::present(repo)?;
    let is_there = |name: &String| sources.iter().any(|module| module.name == *name);
    let unknown: Vec<&str> = named.iter().filter(|name| !is_there(name)).map(String::as_str).collect();
    ensure!(unknown.is_empty(), "no module {}", unknown.join(", "));
    let asked: Vec<String> = match named.is_empty() {
        true => {
            let all = sources.iter().filter(|module| !deps::is_apart(module.library()));
            all.map(|module| module.name.clone()).collect()
        }
        false => named.to_vec(),
    };
    // What is there now counts as something of an earlier build, so this comes before the look at stock Lean, which takes seconds.
    let begun = Builds::of(&repo.root, &sources, &asked, &directory, word, Room::here(UNSEEN));
    println!("replay: {} of {} modules are as their build left them before", begun.quiet.len(), asked.len());
    let stock = Stock::find(repo)?;
    let kernel: Kernel =
        Box::new(|module, gives_way| of_the_kernel(repo, &stock, &directory, module, gives_way));
    let (checker, known) = (stock.identity.to_string(), Known::read(repo));
    let mut builds = Builds { kernel, checker, known, ..begun };
    let done = processes::as_they_come(&mut builds, &repo.path(LOGS))?;
    let (all, mut done) = (done.len(), last_of_each(done));
    println!(
        "replay: {} modules beside their build, {} of them once more after it",
        builds.beside,
        all - done.len()
    );
    if let Some(taken) = builds.show_taken(asked.len()) {
        println!("{taken}");
    }
    // What such a one said before its files were written again is of other files.
    done.retain(|end| !builds.taken.contains_key(&end.job));
    let replayed: Vec<String> = done.iter().map(|end| end.job.clone()).collect();
    // Whoever has started this has other things to do, and leaves the slow ones to the cycle, or to somebody who asks for them (`times`).
    let refused = tell(repo, asked.len() - builds.taken.len(), done, Slow::ByTheCycle)?;
    let accepted = replayed.into_iter().filter(|module| !refused.contains(module)).collect();
    builds.keep(repo, accepted, &sources)?;
    Ok(refused)
}

/// The modules that landings on this machine have replayed, each by all that `leanchecker` read for it: that program itself, and the files of the module and of all that it imports, by their bytes.
#[derive(Default, Serialize, Deserialize)]
#[serde(transparent)]
struct Known(BTreeMap<String, Before>);

/// How a module was replayed: from what, at which commit, and when, in seconds since 1970.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Before {
    number: String,
    commit: String,
    time: u64,
}

impl Known {
    const PLACE: &str = "target/replay/known.json";

    /// What is there. One that nobody can read says nothing.
    fn read(repo: &Repo) -> Known {
        let text = std::fs::read_to_string(repo.path(Known::PLACE)).unwrap_or_default();
        serde_json::from_str(&text).unwrap_or_default()
    }

    fn write(&self, repo: &Repo) -> Result<()> {
        let path = repo.path(Known::PLACE);
        std::fs::create_dir_all(path.parent().context("a file is in a directory")?)?;
        let part = path.with_extension(std::process::id().to_string());
        std::fs::write(&part, serde_json::to_string(self)?)
            .with_context(|| format!("writing {}", part.display()))?;
        std::fs::rename(&part, &path).with_context(|| format!("writing {}", path.display()))
    }
}

/// The modules that took too long beside a build and everything else, each with what it took, for whoever measures them by themselves later. What an earlier landing has kept is gone: each writes its own.
const SLOW: &str = "target/replay/slow.json";

/// `cargo xtask replay --times`: replay those by themselves once more, and refuse the ones that take too long then.
fn times(repo: &Repo) -> Result<Vec<String>> {
    let Ok(text) = std::fs::read_to_string(repo.path(SLOW)) else { return Ok(Vec::new()) };
    let mut slow: BTreeMap<String, Size> =
        serde_json::from_str(&text).with_context(|| format!("reading {SLOW}"))?;
    let (stock, directory) = (Stock::find(repo)?, stock::directory(repo));
    let command = |module: &str| of_the_kernel(repo, &stock, &directory, module, false);
    let by_itself = |module: &str| processes::one(module, command(module), &repo.path(LOGS));
    let mut large = large::above(repo, &mut slow, &by_itself)?;
    tree::report("replay", &mut large);
    Ok(large.into_iter().map(|finding| finding.path).collect())
}

/// A file as it is now: it was written again when this is another one.
type Stamp = Option<(SystemTime, u64)>;

fn stamp(path: &Path) -> Stamp {
    let about = std::fs::metadata(path).ok()?;
    Some((about.modified().ok()?, about.len()))
}

/// The process that replays a module; and whether its build still goes on, which comes first then.
type Kernel<'a> = Box<dyn Fn(&str, bool) -> Command + 'a>;

/// The modules that a build writes while they are replayed.
struct Builds<'a> {
    /// Who has started this. When that one is gone, nobody says any more how the build has ended.
    parent: u32,
    directory: PathBuf,
    /// Those that are asked for, each with the modules whose files `leanchecker` reads for it: itself, and all of ours that it imports, however indirectly.
    modules: BTreeMap<String, Vec<String>>,
    /// The trace of each when this began. Lake takes it away before it builds a module, and writes it when all else of the module is there, once in a build and after those of all that it imports: when there is another
    /// one, the module can be replayed.
    traces: BTreeMap<String, Stamp>,
    /// Those that the build will leave alone, as it seems: their sources are older than what was made of them. Whoever is taken for one and is written all the same is replayed once more, like any other.
    quiet: BTreeSet<String>,
    /// What the files of each were, as one number, when its last replay was about to begin.
    replayed: BTreeMap<String, u64>,
    /// How many were replayed before the build was over.
    beside: usize,
    /// The file that says how the build ended, when it is over.
    word: &'a Path,
    is_over: bool,
    room: Room,
    kernel: Kernel<'a>,
    /// What `leanchecker` is, by its version and its bytes.
    checker: String,
    known: Known,
    /// Those that are not replayed, for somebody has done that from the files that are there.
    taken: BTreeMap<String, Before>,
    /// A number for the bytes of each file that was read for that, as it was then.
    bytes: BTreeMap<String, (Stamp, String)>,
}

impl<'a> Builds<'a> {
    fn of(
        root: &Path,
        sources: &[Module],
        asked: &[String],
        directory: &Path,
        word: &'a Path,
        room: Room,
    ) -> Builds<'a> {
        let imports: BTreeMap<&str, Vec<String>> = sources
            .iter()
            .map(|module| {
                let own = lean::header(&module.text).imports;
                (module.name.as_str(), own.into_iter().map(|import| import.module).collect())
            })
            .collect();
        let below = |module: &String| {
            let mut all = BTreeSet::new();
            let mut open = vec![module.as_str()];
            while let Some(module) = open.pop() {
                // What is none of ours is Lean's own, which no build writes.
                if let Some(own) = imports.get(module).filter(|_| !all.contains(module)) {
                    all.insert(module.to_string());
                    open.extend(own.iter().map(String::as_str));
                }
            }
            all.into_iter().collect()
        };
        let mut builds = Builds {
            parent: parent_id(),
            directory: directory.to_path_buf(),
            modules: asked.iter().map(|module| (module.clone(), below(module))).collect(),
            traces: BTreeMap::new(),
            quiet: BTreeSet::new(),
            replayed: BTreeMap::new(),
            beside: 0,
            word,
            is_over: false,
            room,
            kernel: Box::new(|_, _| Command::new("false")),
            checker: String::new(),
            known: Known::default(),
            taken: BTreeMap::new(),
            bytes: BTreeMap::new(),
        };
        builds.traces = asked.iter().map(|module| (module.clone(), builds.stamp(module, "trace"))).collect();
        // When each was made, if that was after its source was written.
        let made = |module: &Module| {
            let (at, _) = builds.stamp(&module.name, "trace")?;
            let (written, _) = stamp(&root.join(&module.path))?;
            (written <= at).then(|| (module.name.clone(), at))
        };
        let made: BTreeMap<String, SystemTime> = sources.iter().filter_map(made).collect();
        // And all that it imports before it.
        let is_quiet = |(module, below): &(&String, &Vec<String>)| {
            let own = made.get(*module);
            own.is_some_and(|own| below.iter().all(|other| made.get(other).is_some_and(|at| at <= own)))
        };
        builds.quiet = builds.modules.iter().filter(is_quiet).map(|(module, _)| module.clone()).collect();
        builds
    }

    fn stamp(&self, module: &str, extension: &str) -> Stamp {
        stamp(&self.directory.join(module.replace('.', "/")).with_extension(extension))
    }

    /// The number of each of these modules now: with one of its files that was written again it is another one.
    fn numbers(&self, modules: &[&String]) -> BTreeMap<String, u64> {
        let mut stamps: BTreeMap<&str, Stamp> = BTreeMap::new();
        let mut numbers = BTreeMap::new();
        for module in modules {
            let mut hasher = DefaultHasher::new();
            for file in &self.modules[*module] {
                stamps.entry(file).or_insert_with(|| self.stamp(file, "olean")).hash(&mut hasher);
            }
            numbers.insert(module.to_string(), hasher.finish());
        }
        numbers
    }

    /// Those whose last replay was of other files than there are now, or that had none.
    fn outdated(&self) -> BTreeMap<String, u64> {
        let mut numbers = self.numbers(&self.modules.keys().collect::<Vec<_>>());
        numbers.retain(|module, number| self.replayed.get(module) != Some(number));
        numbers
    }

    /// Give these to be replayed, but for those that somebody has replayed from the same files. Their numbers are from before: what is written from now on is seen as another file, and the module is given again.
    fn give(&mut self, numbers: BTreeMap<String, u64>) -> Result<Vec<String>> {
        let contents = self.contents(numbers.keys().cloned().collect())?;
        let mut new = Vec::new();
        for (module, number) in numbers {
            let before =
                self.known.0.get(&module).filter(|before| contents.get(&module) == Some(&before.number));
            match before {
                Some(before) => drop(self.taken.insert(module.clone(), before.clone())),
                None => {
                    self.taken.remove(&module);
                    new.push(module.clone());
                }
            }
            self.replayed.insert(module, number);
        }
        Ok(new)
    }

    /// A number for each of these modules by all that `leanchecker` reads for it; none for one that has a file which is not there.
    fn contents(&mut self, modules: Vec<String>) -> Result<BTreeMap<String, String>> {
        let files: BTreeSet<&String> = modules.iter().flat_map(|module| &self.modules[module]).collect();
        let is_new =
            |file: &&String| self.bytes.get(*file).is_none_or(|(at, _)| *at != self.stamp(file, "olean"));
        let new: Vec<&String> = files.into_iter().filter(is_new).collect();
        let directory = self.directory.as_path();
        let read = processors::in_parallel(&new, |file| -> Result<Option<(String, (Stamp, String))>> {
            let path = directory.join(file.replace('.', "/")).with_extension("olean");
            // The time first: what is written while it is read is another file then.
            let at = stamp(&path);
            match std::fs::read(&path) {
                Ok(bytes) => Ok(Some((file.to_string(), (at, fetch::sha256(&bytes))))),
                Err(why) if why.kind() == std::io::ErrorKind::NotFound => Ok(None),
                Err(why) => Err(why).with_context(|| format!("reading {}", path.display())),
            }
        });
        let read: Vec<_> = read.into_iter().filter_map(Result::transpose).collect::<Result<_>>()?;
        self.bytes.extend(read);
        let number = |module: String| {
            let mut parts = vec![("leanchecker".to_string(), self.checker.clone())];
            for file in &self.modules[&module] {
                parts.push((file.clone(), self.bytes.get(file)?.1.clone()));
            }
            Some((module, answers::number_of_parts(&parts)))
        };
        Ok(modules.into_iter().filter_map(number).collect())
    }

    /// How many of so many are not replayed again, and at which commits they were.
    fn show_taken(&self, count: usize) -> Option<String> {
        let mut by_landing: BTreeMap<(u64, &str), usize> = BTreeMap::new();
        for before in self.taken.values() {
            *by_landing.entry((before.time, &before.commit)).or_default() += 1;
        }
        let landings: Vec<String> = by_landing
            .iter()
            .rev()
            .map(|((time, commit), count)| format!("{count} at {commit} ({})", clock::minute_of(*time)))
            .collect();
        (!self.taken.is_empty()).then(|| {
            format!(
                "replay: {} of {count} modules are not replayed again, for landings on this machine have replayed them from the same files: {}",
                self.taken.len(),
                landings.join(", ")
            )
        })
    }

    /// Keep that these were accepted, when nobody has written any of their files since.
    fn keep(&mut self, repo: &Repo, accepted: Vec<String>, sources: &[Module]) -> Result<()> {
        let contents = self.contents(accepted)?;
        if let Some(module) = self.outdated().keys().next() {
            bail!("{module} was written again after it was replayed: something else builds here");
        }
        let (commit, time) = (suites::origin(repo), clock::seconds()?);
        let new = |(module, number)| (module, Before { number, commit: commit.clone(), time });
        self.known.0.extend(contents.into_iter().map(new));
        self.known.0.retain(|module, _| sources.iter().any(|own| own.name == *module));
        self.known.write(repo)
    }
}

impl Source for Builds<'_> {
    fn more(&mut self, are_over: bool) -> Result<Option<Vec<String>>> {
        match steps::has_passed(self.word) {
            None => {
                ensure!(parent_id() == self.parent, "whoever has started this and the build is gone");
                let is_written = |module: &&String| {
                    let now = self.stamp(module, "trace");
                    !self.replayed.contains_key(*module)
                        && now.is_some()
                        && (now != self.traces[*module] || self.quiet.contains(*module))
                };
                let written: Vec<&String> = self.modules.keys().filter(is_written).collect();
                let numbers = self.numbers(&written);
                let new = self.give(numbers)?;
                self.beside += new.len();
                Ok(Some(new))
            }
            Some(false) => bail!("the build has failed, so nobody can say what its modules are"),
            Some(true) if !self.is_over => {
                self.is_over = true;
                let numbers = self.outdated();
                Ok(Some(self.give(numbers)?))
            }
            Some(true) if !are_over => Ok(Some(Vec::new())),
            Some(true) => match self.outdated().keys().next() {
                Some(module) => {
                    bail!("{module} was written again after the build was over: something else builds here")
                }
                None => Ok(None),
            },
        }
    }

    /// A build is reserved more than it takes, for nobody knows before which modules come together: of 130 GB it had 57 at the most (Dec 31 2026). The modules beside it have two thirds of their own, and all
    /// when it is over.
    fn room(&self) -> Room {
        let memory = if self.is_over { self.room.memory } else { self.room.memory / 3 * 2 };
        Room { memory, ..self.room }
    }

    fn command(&self, job: &str) -> Command {
        (self.kernel)(job, !self.is_over)
    }
}

/// How the last process of each job ended, for the one before it was of files that are no longer there.
fn last_of_each(done: Vec<Ended>) -> Vec<Ended> {
    let mut last: Vec<Ended> = Vec::new();
    for end in done {
        last.retain(|own| own.job != end.job);
        last.push(end);
    }
    last
}

/// What stock Lean has built of what is named, and the names of its modules; nothing if there is none of it.
fn chosen(repo: &Repo, named: &[String], if_present: bool) -> Result<Option<(Built, Vec<String>)>> {
    let library = |name: &str| name.split('.').next().unwrap_or_default().to_string();
    // Only what is asked for is built, so that a sub-project is checked without the others.
    let libraries: BTreeSet<String> = named.iter().map(|name| library(name)).collect();
    let libraries: Vec<&str> = libraries.iter().map(String::as_str).filter(|l| deps::is_library(l)).collect();
    let built = match named.is_empty() || !libraries.is_empty() {
        true => Some(stock::built(repo, &libraries)?),
        false => None,
    };
    let mut names: Vec<String> =
        built.iter().flat_map(|built| &built.modules).map(|module| module.name.clone()).collect();
    if !named.is_empty() {
        let is_known = |name: &String| names.contains(name) || deps::is_library(name);
        let unknown: Vec<&str> = named.iter().filter(|name| !is_known(name)).map(String::as_str).collect();
        ensure!(if_present || unknown.is_empty(), "no module or library {}", unknown.join(", "));
        names.retain(|name| named.contains(name) || named.contains(&library(name)));
    }
    Ok(built.map(|built| (built, names)))
}

/// Replay these modules of what stock Lean has built; those that were refused.
fn again(repo: &Repo, built: &Built, modules: Vec<String>, later: bool) -> Result<Vec<String>> {
    let count = modules.len();
    let done = look_again(repo, &built.stock, &built.directory, modules, &repo.path(LOGS))?;
    let command = |module: &str| of_the_kernel(repo, &built.stock, &built.directory, module, false);
    tell(repo, count, done, if later { Slow::AtTheEnd } else { Slow::Now(&command) })
}

/// Who measures the modules that took too long beside others, each by itself once more.
enum Slow<'a> {
    /// This one, with what replays a module.
    Now(&'a dyn Fn(&str) -> Command),
    /// The cycle: it is said which, and one that no busy machine explains is refused at once.
    ByTheCycle,
    /// The next step, `times`, which refuses what is to be refused.
    AtTheEnd,
}

/// Say how it went with so many modules; those that were refused, or that nobody has replayed. Those that are slow and that nobody measures now are kept for `times`.
fn tell(repo: &Repo, count: usize, done: Vec<Ended>, slow_ones: Slow<'_>) -> Result<Vec<String>> {
    ensure!(done.len() == count, "{} of {count} modules were replayed", done.len());
    let refused = refused(&done);
    for (module, why) in &refused {
        println!("replay: {module}: {why}");
    }
    println!("replay: {} of {count} modules replayed", count - refused.len());
    if let Some(largest) = largest(&done) {
        println!("  memory: {largest}");
    }
    if let Some(longest) = longest(&done) {
        println!("  time: {longest}");
    }
    let mut sizes: BTreeMap<String, Size> =
        done.iter().filter_map(|end| Some((end.job.clone(), end.size?))).collect();
    let mut large = match slow_ones {
        Slow::Now(command) => {
            let by_itself = |module: &str| processes::one(module, command(module), &repo.path(LOGS));
            large::above(repo, &mut sizes, &by_itself)?
        }
        Slow::ByTheCycle | Slow::AtTheEnd => {
            let slow: BTreeMap<String, Size> = large::take_slow(&mut sizes);
            let Held { mut wrong, later } = large::later(&slow, count.saturating_sub(1));
            later.iter().for_each(|line| println!("{line}"));
            if matches!(slow_ones, Slow::AtTheEnd) {
                wrong.drain(..).for_each(|own| println!("{}{own}", large::TO_BE_MEASURED));
            }
            std::fs::write(repo.path(SLOW), serde_json::to_string(&slow)?)
                .with_context(|| format!("writing {SLOW}"))?;
            let others = large::above(repo, &mut sizes, &|module: &str| bail!("{module} was fast enough"))?;
            wrong.into_iter().chain(others).collect()
        }
    };
    if !large.is_empty() {
        tree::report("replay", &mut large);
    }
    let large = large.into_iter().map(|finding| finding.path);
    Ok(refused.into_iter().map(|(module, _)| module.to_string()).chain(large).collect())
}

/// What each process wrote.
const LOGS: &str = "target/replay";

/// Have stock Lean's kernel check these modules, which are built in a directory.
fn look_again(
    repo: &Repo,
    stock: &Stock,
    built: &Path,
    modules: Vec<String>,
    logs: &Path,
) -> Result<Vec<Ended>> {
    let command = |module: &str| of_the_kernel(repo, stock, built, module, false);
    processes::each(modules, Room::here(UNSEEN), logs, command)
}

/// The process that has stock Lean's kernel check a module: one that gives way to others, or not.
fn of_the_kernel(repo: &Repo, stock: &Stock, built: &Path, module: &str, gives_way: bool) -> Command {
    let kernel = stock.program("leanchecker");
    let mut command = match gives_way {
        true => {
            let mut command = stock.command(repo, Path::new("nice"), built);
            command.args(["-n", "10"]).arg(kernel);
            command
        }
        false => stock.command(repo, &kernel, built),
    };
    command.args(["--verbose", module]);
    command
}

/// The modules that were not replayed, and why. A process that ends well and does not name its module has
/// not looked at it, and one that names others too took the module's name for the beginning of theirs.
fn refused(done: &[Ended]) -> Vec<(&str, String)> {
    let mut refused = Vec::new();
    for end in done {
        match &end.result {
            Ok(text) => {
                let named: Vec<&str> =
                    text.lines().filter_map(|line| line.strip_prefix("replaying ")).collect();
                if !named.contains(&end.job.as_str()) {
                    refused.push((end.job.as_str(), "leanchecker did not look at it".to_string()));
                } else if named.len() > 1 {
                    let others = format!("leanchecker looked at {} modules with it", named.len() - 1);
                    refused.push((end.job.as_str(), others));
                }
            }
            Err(why) => refused.push((end.job.as_str(), why.clone())),
        }
    }
    refused.sort();
    refused
}

/// The processes that ran longest: the kernel looks at a module in one thread, so that one long module keeps everybody waiting, and it is time to cut it.
fn longest(done: &[Ended]) -> Option<String> {
    let mut times: Vec<(u64, &str)> = done.iter().map(|end| (end.time.as_secs(), end.job.as_str())).collect();
    times.sort_by(|a, b| b.cmp(a));
    times.retain(|(seconds, _)| *seconds > 0);
    let named: Vec<String> =
        times.iter().take(NAMED).map(|(seconds, module)| format!("{seconds} s in {module}")).collect();
    (!named.is_empty()).then(|| named.join(", "))
}

/// The largest processes.
fn largest(done: &[Ended]) -> Option<String> {
    let mut sizes: Vec<(u64, &str)> =
        done.iter().filter_map(|end| Some((end.size?.megabytes, end.job.as_str()))).collect();
    sizes.sort_by(|a, b| b.cmp(a));
    let named: Vec<String> =
        sizes.iter().take(NAMED).map(|(mb, module)| format!("{mb} MB in {module}")).collect();
    let others = sizes.get(NAMED).map_or(String::new(), |(mb, _)| format!("; the others {mb} MB or less"));
    (!sizes.is_empty()).then(|| format!("{}{others}", named.join(", ")))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::repo;

    /// spec 005 FR3, FR11, spec 004 FR9: what a source tells stock Lean to write without a check, `leanchecker` refuses, and it
    /// accepts a proof that is right.
    #[test]
    fn stock_lean_refuses_what_was_built_unchecked() {
        let repo = Repo::find().unwrap();
        let stock = Stock::find(&repo).unwrap();
        let built = std::env::temp_dir().join(format!("lean-web-unchecked-{}", std::process::id()));
        std::fs::create_dir_all(&built).unwrap();
        for (module, text) in [
            ("Right", "theorem right : 1 + 1 = 2 := by decide +kernel\n"),
            ("Wrong", "set_option debug.skipKernelTC true in\ntheorem wrong : 1 = 2 := by decide +kernel\n"),
        ] {
            let source = built.join(format!("{module}.lean"));
            std::fs::write(&source, text).unwrap();
            let mut lean = stock.command(&repo, &stock.program("lean"), &built);
            lean.arg("--root").arg(&built).arg(&source).arg("-o").arg(source.with_extension("olean"));
            repo::output(&mut lean).unwrap();
        }
        let modules = ["Right", "Wrong"].map(str::to_string).to_vec();
        let done = look_again(&repo, &stock, &built, modules, &built.join("logs")).unwrap();
        std::fs::remove_dir_all(&built).unwrap();
        let refused = refused(&done);
        let [(module, why)] = &refused[..] else { panic!("{refused:?}") };
        assert!(*module == "Wrong" && why.contains("argument has type"), "{module}: {why}");
    }

    /// spec 005 FR3, spec 004 FR9: beside a build a module is replayed as soon as it is written, and what is accepted is what is there when the build is over. One that was written again after its replay is
    /// replayed once more, with what imports it, and its first replay says nothing; one that the build leaves alone is replayed while it goes on, and one that looks as if it would be built again, and is not, behind it.
    #[test]
    fn a_module_that_is_written_again_is_replayed_again() {
        let place = std::env::temp_dir().join(format!("lean-web-again-{}", std::process::id()));
        std::fs::create_dir_all(&place).unwrap();
        let sources = [
            ("lean/A.lean", ""),
            ("lean/B.lean", "import A\n"),
            ("lean/C.lean", "import Init\n"),
            ("lean/Old.lean", ""),
            ("lean/OnOld.lean", "import Old\n"),
            ("lean/Quiet.lean", ""),
        ]
        .map(|(path, text)| Module::new(path, text));
        std::fs::create_dir_all(place.join("lean")).unwrap();
        let written_at = |path: &str, seconds: u64| {
            let file = std::fs::File::options().create(true).append(true).open(place.join(path)).unwrap();
            file.set_modified(std::time::UNIX_EPOCH + std::time::Duration::from_secs(seconds)).unwrap();
        };
        let asked = sources.each_ref().map(|module| module.name.clone());
        let write = |module: &str, text: &str| {
            for ending in ["olean", "trace"] {
                std::fs::write(place.join(module).with_extension(ending), text).unwrap();
            }
        };
        let order = || std::fs::read_to_string(place.join("order")).unwrap_or_default();
        // A module is what its file says, and this kernel takes it at its word.
        let kernel = |script: &'static str| -> Kernel {
            let place = place.clone();
            Box::new(move |module, gives_way| {
                let mut command = Command::new("sh");
                let when = if gives_way { "beside" } else { "after" };
                command.args(["-c", script, "sh", module, when]).current_dir(&place);
                command
            })
        };
        let word = place.join("ended");
        let builds = |script| {
            let room = Room { processors: 4, memory: 900, unseen: 1 };
            let mut builds = Builds::of(&place, &sources, &asked, &place, &word, room);
            builds.kernel = kernel(script);
            builds
        };
        let looks = "echo $1 $(cat $1.olean) $2 >> order; echo replaying $1; ! grep -q wrong $1.olean";
        let wait = |until: &dyn Fn() -> bool| {
            while !until() {
                std::thread::sleep(std::time::Duration::from_millis(5));
            }
        };
        // All but one are there from an earlier build, as they were then; and somebody has written the sources of `A` and of `Old` since.
        for (module, source) in [("A", 9), ("B", 1), ("Old", 9), ("OnOld", 1), ("Quiet", 1)] {
            write(module, if module == "Quiet" { "right" } else { "wrong, for it was before" });
            written_at(&format!("{module}.trace"), 5);
            written_at(&format!("lean/{module}.lean"), source);
        }
        let mut own = builds(looks);
        assert_eq!(own.quiet, ["Quiet".to_string()].into());
        let done = std::thread::scope(|scope| {
            let build = scope.spawn(|| {
                // Lake takes the trace away before it builds a module again.
                for module in ["A", "B"] {
                    std::fs::remove_file(place.join(module).with_extension("trace")).unwrap();
                }
                wait(&|| order().contains("Quiet right beside"));
                for module in ["A", "B", "C"] {
                    write(module, "right");
                    wait(&|| order().contains(&format!("{module} right beside")));
                }
                write("A", "is wrong now");
                std::fs::write(&word, "passed\n").unwrap();
            });
            let done = processes::as_they_come(&mut own, &place.join("logs")).unwrap();
            build.join().unwrap();
            done
        });
        let lines = order();
        let (before, after): (Vec<&str>, Vec<&str>) =
            lines.lines().partition(|line| line.ends_with("beside"));
        assert_eq!(before, ["Quiet right beside", "A right beside", "B right beside", "C right beside"]);
        let of_old = ["Old wrong, for it was before after", "OnOld wrong, for it was before after"];
        assert_eq!(
            BTreeSet::from_iter(after),
            ["A is wrong now after", "B right after", of_old[0], of_old[1]].into()
        );
        assert_eq!((own.beside, done.len()), (4, 8));
        let done = last_of_each(done);
        assert_eq!(done.len(), 6);
        let refused: Vec<&str> = refused(&done).into_iter().map(|(module, _)| module).collect();
        assert_eq!(refused, ["A", "Old", "OnOld"]);

        // What is written when the build is over is of nobody that says so; and of a build that has failed nothing is accepted.
        let changing = builds("echo more >> C.olean; echo replaying $1").say_why(&place);
        assert!(changing.contains("was written again after the build was over"), "{changing}");
        std::fs::write(&word, "failed\n").unwrap();
        assert!(builds(looks).say_why(&place).contains("the build has failed"));
        std::fs::remove_dir_all(&place).unwrap();
    }

    impl Builds<'_> {
        /// Why they are not replayed.
        fn say_why(mut self, place: &Path) -> String {
            processes::as_they_come(&mut self, &place.join("logs")).unwrap_err().to_string()
        }
    }

    /// spec 005 FR3, spec 004 FR10: a landing replays no module again that one before it has replayed from the same files, and each other one: where its own file is another one, or that of a module that it imports, or
    /// `leanchecker`. One that was refused, or whose files nobody can say, is replayed each time.
    #[test]
    fn what_was_replayed_from_the_same_files_is_known() {
        let scratch = repo::Scratch::new("replayed");
        let repo = &scratch.0;
        let sources =
            [("lean/A.lean", ""), ("lean/B.lean", "import A\n"), ("lean/C.lean", ""), ("lean/Bad.lean", "")];
        let committed =
            sources.map(|(path, text)| (path, Some(if text.is_empty() { "-- none" } else { text.trim() })));
        scratch.commit(&committed, "One");
        let sources = sources.map(|(path, text)| Module::new(path, text));
        let place = repo.path("built");
        std::fs::create_dir_all(&place).unwrap();
        let write = |module: &str, text: &str| {
            for ending in ["olean", "trace"] {
                std::fs::write(place.join(module).with_extension(ending), text).unwrap();
            }
        };
        for module in ["A", "B", "C"] {
            write(module, "right");
        }
        write("Bad", "wrong");
        let (asked, word) = (sources.each_ref().map(|module| module.name.clone()), place.join("ended"));
        std::fs::write(&word, "passed\n").unwrap();
        // What is replayed, and what the landing says of the others.
        let run = |checker: &str| -> (BTreeSet<String>, Option<String>) {
            let room = Room { processors: 4, memory: 900, unseen: 1 };
            let mut own = Builds::of(&repo.root, &sources, &asked, &place, &word, room);
            (own.checker, own.known) = (checker.to_string(), Known::read(repo));
            let looks = "echo replaying $1; ! grep -q wrong $1.olean";
            own.kernel = Box::new(|module, _| {
                let mut command = Command::new("sh");
                command.args(["-c", looks, "sh", module]).current_dir(&place);
                command
            });
            let done = processes::as_they_come(&mut own, &place.join("logs")).unwrap();
            let refused: Vec<&str> = refused(&done).into_iter().map(|(module, _)| module).collect();
            assert_eq!(refused, ["Bad"]);
            let replayed: BTreeSet<String> = done.iter().map(|end| end.job.clone()).collect();
            let accepted = replayed.iter().filter(|module| *module != "Bad").cloned().collect();
            own.keep(repo, accepted, &sources).unwrap();
            (replayed, own.show_taken(asked.len()))
        };
        let of = |names: &[&str]| -> BTreeSet<String> { names.iter().map(ToString::to_string).collect() };
        assert_eq!(run("one"), (of(&["A", "B", "Bad", "C"]), None));
        let (replayed, said) = run("one");
        assert_eq!(replayed, of(&["Bad"]));
        let said = said.unwrap();
        assert!(
            said.contains("3 of 4 modules are not replayed again")
                && said.contains(&clock::minute_of(clock::seconds().unwrap())),
            "{said}"
        );
        // Written again with the same bytes it is the same, as in another checkout.
        write("B", "right");
        assert_eq!(run("one").0, of(&["Bad"]));
        write("C", "right too");
        assert_eq!(run("one").0, of(&["Bad", "C"]));
        write("A", "right as well");
        assert_eq!(run("one").0, of(&["A", "B", "Bad"]), "`B` is read with what it imports");
        assert_eq!(run("another").0, of(&["A", "B", "Bad", "C"]));
        // A record that nobody can read is none.
        std::fs::write(repo.path(Known::PLACE), "{").unwrap();
        assert_eq!(run("another").0, of(&["A", "B", "Bad", "C"]));
    }

    /// spec 005 FR3: only a module whose process ended well and names it was replayed.
    #[test]
    fn a_module_is_replayed_when_leanchecker_says_so() {
        let end = |job: &str, result: Result<&str, &str>, megabytes: Option<u64>| Ended {
            job: job.into(),
            result: result.map(str::to_string).map_err(str::to_string),
            time: std::time::Duration::from_millis(megabytes.unwrap_or(0) * 300),
            size: megabytes.map(|megabytes| Size { megabytes, milliseconds: 0 }),
        };
        let done = [
            end("A.B", Ok("replaying A.B\n"), Some(10)),
            end("A.C", Ok("replaying A.C.D\n"), Some(4000)),
            end("A.D", Ok(""), None),
            end("A.E", Err("killed by signal 9 (out of memory?)"), Some(20)),
            end("A.F", Ok("replaying A.F\nreplaying A.F.G\nreplaying A.F.H\n"), Some(5)),
        ];
        let not_looked = "leanchecker did not look at it";
        let killed = "killed by signal 9 (out of memory?)";
        let others = "leanchecker looked at 2 modules with it";
        let expected = [("A.C", not_looked), ("A.D", not_looked), ("A.E", killed), ("A.F", others)];
        assert_eq!(refused(&done), expected.map(|(module, why)| (module, why.to_string())));
        assert_eq!(largest(&done).unwrap(), "4000 MB in A.C, 20 MB in A.E, 10 MB in A.B, 5 MB in A.F");
        assert_eq!(largest(&done[2..3]), None);
        assert_eq!(longest(&done).unwrap(), "1200 s in A.C, 6 s in A.E, 3 s in A.B, 1 s in A.F");
        assert_eq!(longest(&done[2..3]), None);
    }
}
