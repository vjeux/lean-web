//! What each profile prints for the programs of `tests/profiles/`, held against the semantics with that profile and
//! against its engine (spec 002 FR1, spec 012 FR8).
//!
//! A program is a script, which can use what `prelude.js` has. The comments at its top can say:
//! * `// mode: strict`, or `// mode: module`
//! * `// parse`: it is only parsed, and is a program for some and none for others (spec 015 FR7). A module has to say so
//! * `// also: <text>`: another text of which everybody says the same, for the same reason; `⏎` in it ends a line. If
//!   it is parsed in another mode than the program: `// also in strict code:`, `in sloppy code` or `in a module`
//! * `// beside: <text>`: a text of the neighborhood of which every engine says what the semantics says, so a search that comes upon a difference there has found something new; with a mode as above
//! * `// not yet: <profile>, …`: with these profiles the semantics does something else yet
//! * `// open since: <date>`: since when nobody has said who is right
//!
//! A line `// later` begins another script, which runs when the jobs of the one before it are done, and the callbacks that
//! garbage collection left. All of them have `$262.gc`, and `$262.createRealm`, whose result has the new realm's `global`.
//!
//! The comment at its end says what each profile prints, `all:` for what they all do:
//! ```js
//! /* v8, spidermonkey:
//! 1,
//! javascriptcore, test262:
//! throws RangeError
//! */
//! ```

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Answer, Completion, Limits, NOT_YET, OPEN_SINCE, Outcome, Program, Request, Worker};
#[cfg(test)]
use conformance::{GIVEN, Given};

use crate::compare::{Difference, Engine, Ours, REFUSES, TAKES, Way, begins_a_script, ended, write_scripts};
use crate::tokens::shape;

/// The profiles, in the order in which a program names them. The one of test262 has no engine: it does what test262
/// asserts, and otherwise what the standard says.
const PROFILES: [&str; 4] = ["v8", "spidermonkey", "javascriptcore", "test262"];

/// The label for what every profile prints.
const ALL: &str = "all";

/// What a run says: the lines it prints, and how it ends if that is not the normal way.
type Lines = Vec<String>;

#[derive(Debug, PartialEq, Eq)]
struct Case {
    way: Way,
    not_yet: Vec<String>,
    open_since: Option<String>,
    /// Other texts that are only parsed, for the same reason with the same answers, each with its mode if that is not the
    /// program's.
    also: Vec<(Option<&'static str>, String)>,
    /// Texts of the neighborhood, where nobody does anything else.
    beside: Vec<(Option<&'static str>, String)>,
    /// The comments at the top that say none of this, and the program.
    program: String,
    /// What each profile prints, if the program says it.
    prints: BTreeMap<String, Lines>,
}

const MODE: &str = "// mode: ";
const PARSE: &str = "// parse";
const ALSO: [(Option<&str>, &str); 4] = [
    (None, "// also: "),
    (Some("strict"), "// also in strict code: "),
    (Some("non-strict"), "// also in sloppy code: "),
    (Some("module"), "// also in a module: "),
];
const BESIDE: [(Option<&str>, &str); 4] = [
    (None, "// beside: "),
    (Some("strict"), "// beside in strict code: "),
    (Some("non-strict"), "// beside in sloppy code: "),
    (Some("module"), "// beside in a module: "),
];
/// What a text that is only parsed is said to be.
const PROGRAM: &str = "is a program";
const NO_PROGRAM: &str = "is no program";
/// How a comment of a program begins.
const COMMENT: &str = "// ";

impl Case {
    fn read(text: &str) -> Result<Case> {
        let (body, block) = match text.trim_end().strip_suffix("\n*/").and_then(|t| t.rsplit_once("\n/* ")) {
            Some((body, block)) => (body, Some(block)),
            None => (text.trim_end(), None),
        };
        let mut case = Case {
            way: Way { mode: "non-strict", parse: false },
            not_yet: Vec::new(),
            open_since: None,
            also: Vec::new(),
            beside: Vec::new(),
            program: String::new(),
            prints: BTreeMap::new(),
        };
        let mut is_top = true;
        for line in body.lines() {
            is_top &= line.starts_with("//");
            match line {
                PARSE if is_top => case.way.parse = true,
                _ if is_top && line.starts_with(MODE) => {
                    let mut modes = ["strict", "non-strict", "module"].into_iter();
                    let mode = modes.find(|mode| line[MODE.len()..] == **mode);
                    case.way.mode = mode.with_context(|| format!("no such mode: `{line}`"))?;
                }
                _ if is_top && said(line, NOT_YET).is_some() => {
                    let names = said(line, NOT_YET).unwrap_or_default();
                    case.not_yet = names.split(", ").map(str::to_string).collect();
                }
                _ if is_top && said(line, OPEN_SINCE).is_some() => {
                    case.open_since = said(line, OPEN_SINCE).map(str::to_string);
                }
                _ => {
                    let of = |starts: [(Option<&'static str>, &str); 4]| {
                        let (mode, start) =
                            starts.into_iter().find(|(_, start)| is_top && line.starts_with(start))?;
                        Some((mode, line[start.len()..].replace(NEW_LINE, "\n")))
                    };
                    match (of(ALSO), of(BESIDE)) {
                        (Some(also), _) => case.also.push(also),
                        (_, Some(beside)) => case.beside.push(beside),
                        _ => case.program += &format!("{line}\n"),
                    }
                }
            }
        }
        for name in &case.not_yet {
            ensure!(PROFILES.contains(&name.as_str()), "no profile `{name}`");
        }
        let is_parsed = case.way.mode == "module" || !case.also.is_empty() || !case.beside.is_empty();
        ensure!(case.way.parse || !is_parsed, "it is only parsed: `{PARSE}` is missing");
        // The mode is that of the last one only.
        let is_plain = case.way == Way { mode: "non-strict", parse: false };
        ensure!(is_plain || !case.is_several(), "a program of several scripts runs, and is not strict");
        let mut labels: Vec<&str> = Vec::new();
        for line in block.unwrap_or_default().lines() {
            if let Some(names) = label(line) {
                labels = names;
                for name in &labels {
                    let is_new = case.prints.insert(name.to_string(), Vec::new()).is_none();
                    ensure!(is_new, "it says twice what `{name}` prints");
                }
                continue;
            }
            ensure!(!labels.is_empty(), "nobody is said to print `{line}`");
            for name in &labels {
                case.prints.get_mut(*name).context("a label has its lines")?.push(line.to_string());
            }
        }
        Ok(case)
    }

    /// Whether it is several scripts, one after the other.
    fn is_several(&self) -> bool {
        self.program.lines().any(begins_a_script)
    }

    fn write(&self) -> String {
        let mut text = String::new();
        if self.way.mode != "non-strict" {
            text += &format!("{MODE}{}\n", self.way.mode);
        }
        if self.way.parse {
            text += &format!("{PARSE}\n");
        }
        if !self.not_yet.is_empty() {
            text += &format!("{COMMENT}{NOT_YET}{}\n", self.not_yet.join(", "));
        }
        if let Some(date) = &self.open_since {
            text += &format!("{COMMENT}{OPEN_SINCE}{date}\n");
        }
        // What the comments say comes first, and then what else it is about.
        let is_comment =
            |line: &&str| line.starts_with("//") && !(self.also.is_empty() && self.beside.is_empty());
        let comments: String =
            self.program.lines().take_while(is_comment).map(|line| format!("{line}\n")).collect();
        text += &comments;
        for (starts, texts) in [(ALSO, &self.also), (BESIDE, &self.beside)] {
            for (mode, own) in texts {
                let start = starts.into_iter().find(|(name, _)| name == mode).map_or("", |(_, start)| start);
                text += &format!("{start}{}\n", own.replace('\n', NEW_LINE));
            }
        }
        text += &self.program[comments.len()..];
        // Who prints the same is said together.
        let mut groups: Vec<(Vec<&str>, &Lines)> = Vec::new();
        for name in PROFILES {
            let Some(lines) = self.prints.get(name) else { continue };
            match groups.iter_mut().find(|(_, said)| *said == lines) {
                Some((names, _)) => names.push(name),
                None => groups.push((vec![name], lines)),
            }
        }
        text += "/* ";
        for (names, lines) in &groups {
            let names = if names.len() == PROFILES.len() { ALL.to_string() } else { names.join(", ") };
            text += &format!("{names}:\n");
            lines.iter().for_each(|line| text += &format!("{line}\n"));
        }
        text + "*/\n"
    }
}

/// What a comment says after these words.
fn said<'a>(line: &'a str, words: &str) -> Option<&'a str> {
    line.strip_prefix(COMMENT)?.strip_prefix(words)
}

/// The profiles that a line names, if it is a label.
fn label(line: &str) -> Option<Vec<&str>> {
    let names: Vec<&str> = line.strip_suffix(':')?.split(", ").collect();
    match names[..] {
        [ALL] => Some(PROFILES.to_vec()),
        _ => names.iter().all(|name| PROFILES.contains(name)).then_some(names),
    }
}

fn lines(outcome: Outcome, way: Way) -> Lines {
    let Outcome::Answer(answer) = outcome else {
        return vec![format!("gives no answer: {outcome:?}")];
    };
    let end = match (answer.completion, &answer.error) {
        (Completion::Normal, _) => way.parse.then(|| PROGRAM.to_string()),
        (Completion::Throw, _) => Some(ended(&answer)),
        (Completion::ParseError | Completion::EarlyError, _) => Some(NO_PROGRAM.to_string()),
        (completion, error) => {
            let why = error.as_ref().map_or(String::new(), |error| format!(": {}", error.message));
            Some(format!("stops: {}{why}", format!("{completion:?}").to_lowercase()))
        }
    };
    let Answer { mut printed, .. } = answer;
    printed.extend(end);
    printed
}

/// What ends a line in a text that has one line to stand in.
const NEW_LINE: &str = "⏎";

/// What a runner says about a program, asked by `ask`. A text that the program is said to stand for, but that the runner
/// says something else about, is named with that. `also` is a file to write these to.
fn say_all(
    request: &Request,
    case: &Case,
    also: &Path,
    mut ask: impl FnMut(&Request) -> Result<Outcome>,
) -> Result<Lines> {
    let mut said = lines(ask(request)?, case.way);
    let mut others = Vec::new();
    for (mode, text) in &case.also {
        std::fs::write(also, text).with_context(|| format!("writing {}", also.display()))?;
        let test = also.to_str().context("a path is not UTF-8")?.to_string();
        let request = Request { test, mode: mode.unwrap_or(request.mode), ..request.clone() };
        let other = lines(ask(&request)?, case.way);
        if other != said {
            others.push(format!("but `{}` {}", text.replace('\n', NEW_LINE), other.join(" ")));
        }
    }
    said.extend(others);
    Ok(said)
}

/// What a runner says of the texts beside a program, each with the text.
fn say_beside(
    request: &Request,
    case: &Case,
    file: &Path,
    mut ask: impl FnMut(&Request) -> Result<Outcome>,
) -> Result<Vec<(String, String)>> {
    let say = |(mode, text): &(Option<&'static str>, String)| {
        std::fs::write(file, text).with_context(|| format!("writing {}", file.display()))?;
        let test = file.to_str().context("a path is not UTF-8")?.to_string();
        let request = Request { test, mode: mode.unwrap_or(request.mode), ..request.clone() };
        Ok((text.replace('\n', NEW_LINE), lines(ask(&request)?, case.way).join(" ")))
    };
    case.beside.iter().map(say).collect()
}

/// What the semantics says with a profile, and its engine if that is there.
struct Said {
    ours: Lines,
    theirs: Option<Lines>,
    /// The texts beside the program of which the two do not say the same.
    apart: Vec<String>,
}

/// What an engine did. Without an answer there is nothing to hold it to, and nothing that an update could write.
fn answered(outcome: Outcome, path: &Path) -> Result<Outcome> {
    match &outcome {
        Outcome::Answer(_) => Ok(outcome),
        other => bail!("the engine gives no answer to {}: {other:?}", path.display()),
    }
}

/// What a program says with one profile. `ours` is a process of the semantics with that profile, and `also` and `scripts` are files
/// that nobody else writes.
fn say(
    (path, case): &(PathBuf, Case),
    ours: &mut Worker,
    engine: Option<&Program>,
    limits: Limits,
    prelude: &str,
    [also, scripts]: &[PathBuf; 2],
) -> Result<Said> {
    let (before, test) = match case.is_several() {
        true => write_scripts(&case.program, scripts)?,
        false => (Vec::new(), path.to_str().context("a path is not UTF-8")?.to_string()),
    };
    let request = Request {
        test,
        mode: case.way.mode,
        preludes: [prelude.to_string()].into_iter().chain(before).collect(),
        steps: limits.steps,
        can_block: None,
        parse: case.way.parse,
    };
    let mut apart = Vec::new();
    let theirs = match engine {
        Some(engine) => {
            // A process for each program: what one does to `RegExp[Symbol.species]`, V8 remembers for all realms.
            let mut engine = Worker::new(engine.clone(), limits);
            let here = say_beside(&request, case, also, |request| ours.ask(request))?;
            let there = say_beside(&request, case, also, |request| answered(engine.ask(request)?, path))?;
            let pairs = here.into_iter().zip(there).filter(|(here, there)| here != there);
            apart.extend(pairs.map(|((text, here), (_, there))| {
                format!("beside it, `{text}` {there}, and the semantics says that it {here}")
            }));
            Some(say_all(&request, case, also, |request| answered(engine.ask(request)?, path))?)
        }
        None => None,
    };
    Ok(Said { ours: say_all(&request, case, also, |request| ours.ask(request))?, theirs, apart })
}

/// Run every program with every profile, `jobs` at once: what is said, by the profile and then by the program.
fn say_each(
    cases: &[(PathBuf, Case)],
    ours: &Ours,
    engines: &[(Engine, Program)],
    limits: Limits,
    prelude: &str,
    jobs: usize,
) -> Result<Vec<Vec<Said>>> {
    let next = AtomicUsize::new(0);
    let work = |thread: usize| -> Result<Vec<(usize, Said)>> {
        let files =
            ["also", "script"].map(|name| Path::new(prelude).with_file_name(format!("{name}-{thread}.js")));
        // The process of the semantics that this thread has: for one profile at a time, which come one after the other.
        let mut own: Option<(&str, Worker)> = None;
        let mut said = Vec::new();
        loop {
            let i = next.fetch_add(1, Ordering::Relaxed);
            let Some(profile) = PROFILES.get(i / cases.len()) else { return Ok(said) };
            let (_, ours) = match own.take() {
                Some(worker) if worker.0 == *profile => own.insert(worker),
                _ => own.insert((profile, Worker::new(ours.with_profile(profile), limits))),
            };
            let engine = engines.iter().find(|(engine, _)| engine.profile == *profile).map(|(_, p)| p);
            said.push((i, say(&cases[i % cases.len()], ours, engine, limits, prelude, &files)?));
        }
    };
    let mut all = std::thread::scope(|scope| {
        let work = &work;
        let threads: Vec<_> = (0..jobs.clamp(1, PROFILES.len() * cases.len()))
            .map(|thread| scope.spawn(move || work(thread)))
            .collect();
        let said = threads.into_iter().map(|thread| thread.join().expect("no thread panicked"));
        said.collect::<Result<Vec<_>>>()
    })?
    .into_iter()
    .flatten()
    .collect::<Vec<_>>();
    all.sort_unstable_by_key(|(i, _)| *i);
    let mut all = all.into_iter().map(|(_, said)| said);
    Ok(PROFILES.iter().map(|_| all.by_ref().take(cases.len()).collect()).collect())
}

/// Hold the programs to what they say, or with `update` make them say it: what the engines print, and for the
/// profile of test262 what the semantics prints. Whether all is as they say.
pub fn check(
    paths: &[PathBuf],
    ours: &Ours,
    engines: &[(Engine, Program)],
    limits: Limits,
    prelude: &str,
    jobs: usize,
    update: bool,
) -> Result<bool> {
    ensure!(!paths.is_empty(), "there are no programs");
    let read = |path: &PathBuf| -> Result<(PathBuf, Case)> {
        let text = std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
        Ok((path.clone(), Case::read(&text).with_context(|| format!("reading {}", path.display()))?))
    };
    let mut cases: Vec<(PathBuf, Case)> = paths.iter().map(read).collect::<Result<_>>()?;
    let said = say_each(&cases, ours, engines, limits, prelude, jobs)?;
    let mut wrong = 0;
    for (i, (path, case)) in cases.iter_mut().enumerate() {
        let said = PROFILES.iter().zip(&said).map(|(profile, said)| (*profile, &said[i]));
        for (profile, Said { apart, .. }) in said.clone() {
            for text in apart {
                wrong += 1;
                println!("{}: with `{profile}`, {text}", path.display());
            }
        }
        if update {
            for profile in update_case(case, said) {
                wrong += 1;
                println!("{}: {}", path.display(), unsaid(profile));
            }
            std::fs::write(path.as_path(), case.write())
                .with_context(|| format!("writing {}", path.display()))?;
            continue;
        }
        for (profile, said) in said {
            for complaint in complaints(case, profile, said) {
                wrong += 1;
                println!("{}: {complaint}", path.display());
            }
        }
    }
    summary(&cases);
    Ok(wrong == 0)
}

/// Make a program say what the engines print. What is there for a profile without an engine stays: somebody has written it. Where nothing is there, nobody takes it from what the semantics prints, for that says nothing of what the text
/// asks for (spec 006 DEC-27): these profiles come back.
fn update_case<'a>(
    case: &mut Case,
    said: impl Iterator<Item = (&'static str, &'a Said)>,
) -> Vec<&'static str> {
    case.not_yet.clear();
    let mut without = Vec::new();
    for (profile, Said { ours, theirs, .. }) in said {
        let Some(prints) = theirs.as_ref().or(case.prints.get(profile)).cloned() else {
            without.push(profile);
            continue;
        };
        if prints != *ours {
            case.not_yet.push(profile.to_string());
        }
        case.prints.insert(profile.to_string(), prints);
    }
    without
}

/// What is wrong with a program that doesn't say what a profile prints: an engine says it, and what the text asks for is written by whoever reads the text.
fn unsaid(profile: &str) -> String {
    let who = match profile {
        "test262" => "write down what the text asks for, before our program is asked (spec 006 FR17, DEC-27)",
        _ => "`cargo xtask profiles --update` does, where its engine is there",
    };
    format!("it does not say what `{profile}` prints: {who}")
}

/// What is not as a program says, for one profile.
fn complaints(case: &Case, profile: &str, Said { ours, theirs, .. }: &Said) -> Vec<String> {
    let Some(prints) = case.prints.get(profile) else { return vec![unsaid(profile)] };
    let show = |lines: &Lines| if lines.is_empty() { "nothing".to_string() } else { lines.join(" ⏎ ") };
    let mut found = Vec::new();
    match (case.not_yet.iter().any(|name| name == profile), ours == prints) {
        (false, false) => found.push(format!(
            "with the profile `{profile}` it should print\n  {}\nand the semantics prints\n  {}",
            show(prints),
            show(ours)
        )),
        (true, true) => found.push(format!(
            "the profile `{profile}` does what its engine does now: `// not yet` has one too many"
        )),
        _ => {}
    }
    if let Some(theirs) = theirs.as_ref().filter(|theirs| *theirs != prints) {
        found.push(format!(
            "the engine of `{profile}` should print\n  {}\nand prints\n  {}",
            show(prints),
            show(theirs)
        ));
    }
    found
}

fn summary(cases: &[(PathBuf, Case)]) {
    let open: Vec<&String> = cases.iter().filter_map(|(_, case)| case.open_since.as_ref()).collect();
    let not_yet =
        cases.iter().filter(|(_, case)| !case.not_yet.is_empty() && case.open_since.is_none()).count();
    let since = open.iter().min().map_or(String::new(), |date| format!(", the oldest since {date}"));
    println!(
        "{} programs with what each profile prints: {not_yet} for what a profile does not do yet, {} open{since}",
        cases.len(),
        open.len()
    );
}

/// The kept programs that are only parsed. A search that comes upon one of them again has found nothing new.
#[derive(Default)]
pub struct Known {
    texts: Vec<Kept>,
}

/// A kept program that is only parsed, or a text that it stands for.
struct Kept {
    /// The name of the case, as its row has it.
    name: String,
    mode: &'static str,
    shape: String,
    /// The profiles that do not do as their engine yet.
    not_yet: Vec<String>,
    /// What the engines say about it.
    prints: BTreeMap<String, Lines>,
}

impl Known {
    pub fn load(directory: &Path) -> Result<Known> {
        let mut texts = Vec::new();
        for path in crate::programs(directory)? {
            let text =
                std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
            let case = Case::read(&text).with_context(|| format!("reading {}", path.display()))?;
            // One about which nobody says anything else than the text shows no difference: one that a search finds there is ours.
            if case.way.parse && !case.not_yet.is_empty() {
                let name = path.file_stem().and_then(|name| name.to_str()).context("a file has a name")?;
                texts.extend(Kept::of(name, &case));
            }
        }
        Ok(Known { texts })
    }

    /// The kept program that shows this difference: it has the shape of the text and is parsed in the same mode, and each
    /// engine says the same about it. One of the others can say something else where it differs as well: for that it has a kept program of its own.
    pub fn name(&self, text: &str, mode: &str, difference: &Difference, engines: &[Engine]) -> Option<&str> {
        let shape = shape(text);
        let says = |kept: &Kept, name: &str, said: &str| {
            let profile = engines.iter().find(|engine| engine.name == name).map(|engine| engine.profile);
            let is_said = [(TAKES, PROGRAM), (REFUSES, NO_PROGRAM)].iter().find(|(is, _)| *is == said);
            match (profile.and_then(|profile| kept.prints.get(profile)), is_said) {
                (Some(prints), Some((_, line))) => prints == &[line.to_string()],
                _ => false,
            }
        };
        let own = engines.iter().find(|engine| engine.name == difference.engine).map(|engine| engine.profile);
        let differs_too = |name: &str| difference.differ_too.iter().any(|(other, _)| other == name);
        let is_it = |kept: &&Kept| {
            (kept.mode, &kept.shape) == (mode, &shape)
                && own.is_some_and(|own| kept.not_yet.iter().any(|profile| profile == own))
                && difference.answers().all(|(name, said)| says(kept, name, said) || differs_too(name))
        };
        self.texts.iter().find(is_it).map(|kept| kept.name.as_str())
    }
}

impl Kept {
    /// What a program shows, and what it says that others show.
    fn of(name: &str, case: &Case) -> Vec<Kept> {
        // The engines may see something else in a text without the comments above it.
        let program: Vec<&str> = case.program.lines().skip_while(|line| line.starts_with("//")).collect();
        let program = (None, program.join("\n"));
        let kept = |(mode, text): &(Option<&'static str>, String)| Kept {
            name: name.to_string(),
            mode: mode.unwrap_or(case.way.mode),
            shape: shape(text),
            not_yet: case.not_yet.clone(),
            prints: case.prints.clone(),
        };
        case.also.iter().chain([&program]).map(kept).collect()
    }
}

/// The cases in which not all do the same, programs and inputs for the references of the sub-projects, by their names, a text's own with its folder:
/// each with the profiles that do not do so yet. One that nobody has explained is not among them.
#[cfg(test)]
fn departures(directory: &Path, folder: &str) -> Result<Vec<(String, Vec<String>)>> {
    let mut found = Vec::new();
    for path in crate::files(directory, &["js", GIVEN])? {
        let text = std::fs::read_to_string(&path)?;
        let (gives, not_yet, open_since) = if path.extension().is_some_and(|ending| ending == GIVEN) {
            let case = Given::read(&text).with_context(|| path.display().to_string())?;
            (case.gives, case.not_yet, case.open_since)
        } else {
            let case = Case::read(&text)?;
            (case.prints, case.not_yet, case.open_since)
        };
        let is_one = gives.values().any(|lines| Some(lines) != gives.values().next());
        if (is_one || !not_yet.is_empty()) && open_since.is_none() {
            let name = path.file_stem().and_then(|name| name.to_str()).context("a file has a name")?;
            found.push((format!("{folder}{name}"), not_yet));
        }
    }
    for entry in std::fs::read_dir(directory)? {
        let path = entry?.path();
        if path.is_dir() {
            let name = path.file_name().and_then(|name| name.to_str()).context("a folder has a name")?;
            found.extend(departures(&path, &format!("{folder}{name}/"))?);
        }
    }
    found.sort();
    Ok(found)
}

/// The lines of `docs/disagreements.md` that name a case, each with the profiles that its last column says do not do so yet. A line whose first
/// cell begins like a name and is none is an error.
#[cfg(test)]
fn recorded(page: &str) -> Result<Vec<(String, Vec<String>)>> {
    let is_name = |text: &str| {
        !text.is_empty() && text.bytes().all(|b| b.is_ascii_alphanumeric() || b"-/".contains(&b))
    };
    let quoted = |cell: &str| -> Vec<String> {
        cell.split('`').skip(1).step_by(2).filter(|text| is_name(text)).map(str::to_string).collect()
    };
    let mut found = Vec::new();
    for line in page.lines() {
        let Some(cells) = line.strip_prefix("| `").and_then(|line| line.strip_suffix('|')) else { continue };
        let case =
            cells.split(" | ").next().and_then(|case| case.strip_suffix('`')).filter(|case| is_name(case));
        let last = cells.trim_end_matches(' ').rsplit('|').next().unwrap_or_default();
        found.push((case.with_context(|| format!("no name of a case: `{line}`"))?.to_string(), quoted(last)));
    }
    found.sort();
    Ok(found)
}

/// The cases that Node's section of `DIFFERENCES.md` and `docs/open-points.md` name by their files, as often as they do. These two have what the first page has no line for: Node beside a standard
/// that the semantics goes by, and what a text leaves open (spec 004 FR26).
#[cfg(test)]
fn named_elsewhere(differences: &str, open_points: &str) -> Vec<String> {
    let node = conformance::of_node(differences);
    let names = |page: &str| -> Vec<String> {
        let paths = page.split("`tests/profiles/").skip(1).filter_map(|rest| rest.split_once('`'));
        paths.filter_map(|(path, _)| path.strip_suffix(".case")).map(str::to_string).collect()
    };
    [names(node), names(open_points)].concat()
}

#[cfg(test)]
mod tests {
    use super::*;

    const TEXT: &str = "// mode: strict\n// not yet: v8\n// open since: 2026-12-28\n// Why.\nprint(1);\n\
                        /* v8, spidermonkey:\n1\n2:\njavascriptcore, test262:\nthrows RangeError\n*/\n";

    /// spec 012 FR8, spec 004 FR20: a program says what each profile prints, and is written as it was read.
    #[test]
    fn profile_programs_round_trip() {
        let case = Case::read(TEXT).unwrap();
        assert_eq!(case.way, Way { mode: "strict", parse: false });
        assert_eq!(
            (case.not_yet.as_slice(), case.open_since.as_deref()),
            (&["v8".to_string()][..], Some("2026-12-28"))
        );
        assert_eq!(case.program, "// Why.\nprint(1);\n");
        assert_eq!(case.prints["spidermonkey"], ["1", "2:"]);
        assert_eq!(case.prints["test262"], ["throws RangeError"]);
        assert_eq!(case.write(), TEXT);
        let all = "print(1);\n/* all:\n1\n*/\n";
        assert_eq!(Case::read(all).unwrap().prints.len(), PROFILES.len());
        assert_eq!(Case::read(all).unwrap().write(), all);
        assert!(Case::read("print(1);\n").unwrap().prints.is_empty());
        let parsed = "// mode: module\n// parse\n// Why.\n// also: import {}⏎from ''\n// also in strict code: a\nimport '';\n\
                      /* all:\nis a program\n*/\n";
        let also = [(None, "import {}\nfrom ''".to_string()), (Some("strict"), "a".to_string())];
        assert_eq!(Case::read(parsed).unwrap().also, also);
        assert_eq!(Case::read(parsed).unwrap().way, Way { mode: "module", parse: true });
        assert_eq!(Case::read(parsed).unwrap().write(), parsed);
        assert!(Case::read("// mode: module\nimport '';\n").is_err());
        assert!(Case::read("// also: 2;\n1;\n").is_err());
        assert!(Case::read("// mode: sloppy\n1;\n").is_err());
        // Several scripts, one after the other: the mode would be that of the last one only.
        for later in ["// later", "// later "] {
            assert!(Case::read(&format!("print(1);\n{later}\nprint(2);\n")).unwrap().is_several());
        }
        assert!(Case::read("// mode: strict\nprint(1);\n// later\nprint(2);\n").is_err());
        for wrong in ["// not yet: v9\n1;\n", "1;\n/* 2\n*/\n", "1;\n/* v8:\n1\nv8:\n2\n*/\n"] {
            assert!(Case::read(wrong).is_err(), "{wrong}");
        }
    }

    /// spec 004 FR7, FR20: an engine that gives no answer is an error, and not what it prints.
    #[test]
    fn an_engine_has_to_answer() {
        let refused = answered(Outcome::Broken("it could not open the file".into()), Path::new("a.js"));
        assert!(refused.unwrap_err().to_string().contains("a.js"));
        assert!(answered(Outcome::OutOfTime, Path::new("a.js")).is_err());
    }

    /// spec 015 FR7, spec 004 FR6: a text that is refused or taken as a kept program says, in the same mode, and has its
    /// shape or that of one that it stands for, is known. With another answer it is new.
    #[test]
    fn known_programs_are_found_again() {
        let engines = [("V8", "v8"), ("SpiderMonkey", "spidermonkey"), ("JavaScriptCore", "javascriptcore")]
            .map(|(name, profile)| Engine { name, profile });
        let kept = "// mode: strict\n// parse\n// not yet: v8\n// Why.\n// also: f()++\n// also in sloppy code: f() ??= 1\nf() = 1;\n\
                    /* v8:\nis a program\nspidermonkey, javascriptcore, test262:\nis no program\n*/\n";
        let known = Known { texts: Kept::of("a", &Case::read(kept).unwrap()) };
        let difference = |others: [&str; 2]| Difference {
            engine: "V8".into(),
            what: "whether it is a program",
            line: None,
            ours: REFUSES.into(),
            theirs: TAKES.into(),
            others: vec![
                ("SpiderMonkey".into(), others[0].into()),
                ("JavaScriptCore".into(), others[1].into()),
            ],
            differ_too: Vec::new(),
        };
        let name = |text: &str, mode: &str, others| known.name(text, mode, &difference(others), &engines);
        let alone = [REFUSES, REFUSES];
        assert_eq!(name("name ( ) = 2;\n", "strict", alone), Some("a"));
        assert_eq!(name("g()++", "strict", alone), Some("a"));
        assert_eq!(name("g() ??= 2", "non-strict", alone), Some("a"));
        assert_eq!(name("g()--", "strict", alone), None);
        assert_eq!(name("g()++", "non-strict", alone), None);
        assert_eq!(name("g()++", "strict", [TAKES, REFUSES]), None);
        // What another engine does otherwise, too, has a kept program of its own or is new by itself.
        let two = Difference {
            differ_too: vec![("SpiderMonkey".into(), REFUSES.into())],
            ..difference([TAKES, REFUSES])
        };
        assert_eq!(known.name("g()++", "strict", &two, &engines), Some("a"));
        assert_eq!(known.name("g()++", "strict", &two.each()[1], &engines), None);
        // Where the profile does as its engine, a difference is ours, and new.
        let known =
            Known { texts: Kept::of("a", &Case::read(&kept.replace("not yet: v8", "Done.")).unwrap()) };
        assert_eq!(known.name("g()++", "strict", &difference(alone), &engines), None);
    }

    /// spec 004 FR6: what a search takes for known is what the kept programs show, and nothing beside it: each of them that an engine does otherwise has a text of the neighborhood, and none of those has
    /// the shape of a kept one in the same mode.
    #[test]
    fn texts_beside_a_kept_one_are_new() {
        let directory = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/profiles");
        let known = Known::load(&directory).unwrap();
        // Each has the name by which its row goes, or a search that comes upon it would stop (`conformance::Compared`).
        let page = std::fs::read_to_string(directory.join("../../docs/disagreements.md")).unwrap();
        let rows: Vec<String> = recorded(&page).unwrap().into_iter().map(|(name, _)| name).collect();
        let nowhere: Vec<&String> =
            known.texts.iter().map(|kept| &kept.name).filter(|name| !rows.contains(name)).collect();
        assert_eq!(nowhere, Vec::<&String>::new());
        let (mut without, mut taken) = (Vec::new(), Vec::new());
        for path in crate::programs(&directory).unwrap() {
            let case = Case::read(&std::fs::read_to_string(&path).unwrap()).unwrap();
            let name = path.file_name().unwrap().to_str().unwrap().to_string();
            if !case.way.parse || case.not_yet.is_empty() {
                continue;
            }
            if case.beside.is_empty() {
                without.push(name.clone());
            }
            for (mode, text) in &case.beside {
                let (mode, shape) = (mode.unwrap_or(case.way.mode), shape(text));
                let found = known.texts.iter().filter(|kept| (kept.mode, &kept.shape) == (mode, &shape));
                taken.extend(found.map(|kept| format!("{name}: `{text}` is taken for {}", kept.name)));
            }
        }
        assert_eq!((without, taken), (Vec::<String>::new(), Vec::<String>::new()));
    }

    /// spec 002 FR1, spec 012 FR8: every program gets an engine that has run no other one, for an engine can remember what a program did in
    /// a realm of its own. The semantics remembers nothing, so one process answers for all.
    #[test]
    fn an_engine_has_run_no_other_program() {
        // It prints the how manieth question this is.
        let answer = r#"{"completion":"normal","in":null,"error":null,"printed":["N"],"async":null,"steps":1,"recomputed":0}"#;
        let script = format!(
            "n=0; while read -r line; do n=$((n+1)); printf '%s\\n' '{answer}' | sed \"s/N/$n/\"; done"
        );
        let stand_in = Program { path: "sh".into(), args: vec!["-c".into(), script] };
        let limits = Limits { steps: 1, time: std::time::Duration::from_secs(20), memory: 4096 };
        let case = |name: &str| (PathBuf::from(name), Case::read("log(1);\n").unwrap());
        let cases = [case("a.js"), case("b.js"), case("c.js")];
        let engine = Engine { name: "V8", profile: "v8" };
        let engines = [(engine, stand_in.clone())];
        let ours = Ours { runner: stand_in, locales: Vec::new() };
        let said = say_each(&cases, &ours, &engines, limits, "prelude.js", 1).unwrap();
        let of =
            |lines: fn(&Said) -> &Lines| said[0].iter().map(|said| lines(said).join(" ")).collect::<Vec<_>>();
        assert_eq!(of(|said| said.theirs.as_ref().unwrap()), ["1", "1", "1"]);
        assert_eq!(of(|said| &said.ours), ["1", "2", "3"]);
    }

    /// spec 004 FR20, spec 002 FR10: programs run at once, and what is said of one with a profile is never taken for another's.
    #[test]
    fn answers_keep_their_places() {
        // It prints its profile and the program that it is asked for, and takes its time for the first one.
        let script = r#"while read -r line; do name=$(printf '%s' "$line" | sed 's/.*"test":"\([^"]*\)".*/\1/');
            case $name in a.js) sleep 0.2;; esac;
            printf '{"completion":"normal","in":null,"error":null,"printed":["%s %s"],"async":null,"steps":1,"recomputed":0}\n' "$1" "$name"; done"#;
        let runner = Program { path: "sh".into(), args: vec!["-c".into(), script.into()] };
        let stand_in = Ours { runner, locales: Vec::new() };
        let limits = Limits { steps: 1, time: std::time::Duration::from_secs(20), memory: 4096 };
        let names = ["a.js", "b.js", "c.js"];
        let cases = names.map(|name| (PathBuf::from(name), Case::read("log(1);\n").unwrap()));
        for jobs in [1, 5, 100] {
            let said = say_each(&cases, &stand_in, &[], limits, "prelude.js", jobs).unwrap();
            assert_eq!(said.len(), PROFILES.len());
            for (profile, said) in PROFILES.into_iter().zip(&said) {
                let said: Vec<String> = said.iter().map(|said| said.ours.join(" ")).collect();
                assert_eq!(said, names.map(|name| format!("{profile} {name}")), "{jobs}");
            }
        }
    }

    /// spec 002 FR1, spec 012 FR8, spec 004 FR20: a profile and its engine are held to what a program says of them, and
    /// what a profile does not do yet has to differ.
    #[test]
    fn profiles_and_engines_are_held_to_the_lines() {
        let mut case = Case::read(TEXT).unwrap();
        let lines = |text: &str| -> Lines { text.lines().map(str::to_string).collect() };
        let mut found = |profile: &str, not_yet: &[&str], ours: &str, theirs: Option<&str>| {
            case.not_yet = not_yet.iter().map(|name| name.to_string()).collect();
            let said = Said { ours: lines(ours), theirs: theirs.map(lines), apart: Vec::new() };
            complaints(&case, profile, &said).len()
        };
        assert_eq!(found("v8", &[], "1\n2:", Some("1\n2:")), 0);
        assert_eq!(found("v8", &[], "1", Some("1\n2:")), 1);
        assert_eq!(found("v8", &["v8"], "1", Some("1\n2:")), 0);
        assert_eq!(found("v8", &["v8"], "1\n2:", Some("1\n2:")), 1);
        assert_eq!(found("v8", &["v8"], "1", Some("1")), 1);
        assert_eq!(found("v8", &[], "1", Some("1")), 2);
        assert_eq!(found("test262", &[], "throws RangeError", None), 0);
        // An update takes over what the engines print, and leaves the lines of test262's profile alone.
        let said = |ours: &str, theirs: Option<&str>| Said {
            ours: lines(ours),
            theirs: theirs.map(lines),
            apart: Vec::new(),
        };
        let now = [said("1", Some("3")), said("1", None), said("4", Some("4")), said("5", None)];
        assert_eq!(update_case(&mut case, PROFILES.into_iter().zip(&now)), [""; 0]);
        assert_eq!(case.prints["v8"], ["3"]);
        assert_eq!(case.prints["spidermonkey"], ["1", "2:"]);
        assert_eq!(case.prints["javascriptcore"], ["4"]);
        assert_eq!(case.prints["test262"], ["throws RangeError"]);
        assert_eq!(case.not_yet, ["v8", "spidermonkey", "test262"]);
        case.prints.remove("v8");
        let nothing = Said { ours: Vec::new(), theirs: None, apart: Vec::new() };
        assert_eq!(complaints(&case, "v8", &nothing).len(), 1);
        // And what nobody has said is never what the semantics prints, for whoever takes that down has read no text.
        case.prints.remove("test262");
        let now = [said("1", Some("3")), said("1", None), said("4", Some("4")), said("5", None)];
        assert_eq!(update_case(&mut case, PROFILES.into_iter().zip(&now)), ["test262"]);
        assert!(!case.prints.contains_key("test262") && case.prints["v8"] == ["3"]);
        assert!(complaints(&case, "test262", &now[3])[0].contains("write down what the text asks for"));
    }

    /// spec 004 FR26, FR20, spec 002 FR1, spec 003 FR15: every program and every input in which not all do the same, of every text, has one place: a line in the page of where
    /// implementations depart from their texts, with the profiles that do not do so yet, or, when no profile is behind, an entry in Node's section of `DIFFERENCES.md` or a row in
    /// `docs/open-points.md`. And nothing else has one.
    #[test]
    fn disagreements_names_every_departure() {
        let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let page = std::fs::read_to_string(repo.join("docs/disagreements.md")).unwrap();
        let cases = departures(&repo.join("tests/profiles"), "").unwrap();
        assert!(cases.len() > 70 && cases.iter().any(|(_, not_yet)| not_yet.is_empty()), "{}", cases.len());
        let read = |path: &str| std::fs::read_to_string(repo.join(path)).unwrap();
        let mut there = recorded(&page).unwrap();
        let others = named_elsewhere(&read("DIFFERENCES.md"), &read("docs/open-points.md"));
        assert!(others.len() > 50, "{}", others.len());
        there.extend(others.into_iter().map(|name| (name, Vec::new())));
        there.sort();
        assert_eq!(there, cases);
        assert!(cases.iter().any(|(name, _)| repo.join(format!("tests/profiles/{name}.{GIVEN}")).is_file()));
        let table = "| Case | What |\n|---|---|\n| `a-b` | x | y | `v8`, `spidermonkey` |\n| `url/c` | `x` | y | |\n| – | x | y | |\n";
        let lines = recorded(table).unwrap();
        assert_eq!(
            lines,
            [("a-b".into(), vec!["v8".into(), "spidermonkey".into()]), ("url/c".into(), vec![])]
        );
        for wrong in ["| `a b` | x | y | |\n", "| `a-b | x | y | |\n", "| `a-b` and more | x | y | |\n"] {
            assert!(recorded(&format!("{table}{wrong}")).is_err(), "{wrong}");
        }
        let differences = "# A\n\n## Others\n\n`tests/profiles/rfc1/a.case`\n\n## Node\n\n### One\n\n- **Tests**: `tests/profiles/rfc1/b.case`, `tests/profiles/c.js`.\n";
        let open_points = "| x | (`tests/profiles/rfc1/d.case`), (`tests/profiles/rfc2/e-f.case`) |\n";
        assert_eq!(named_elsewhere(differences, open_points), ["rfc1/b", "rfc1/d", "rfc2/e-f"]);
    }
}
