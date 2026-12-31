//! Cases that are a line each (spec 004 FR6, spec 006 FR16): calls of Temporal, which `temporal.txt` writes, the years of its calendars,
//! what it knows of time zones, with calls around the changes of their clocks, which `zones.txt` writes, and texts of JSON (`json.rs`). All engines say what comes of a line,
//! and so does the semantics, with the profile of each of them in turn: no profile has a Temporal of its own. But each has time zones of its
//! own, those of its engine's version of the database, so for them every engine is held against its own profile.
//! Where an engine does something else, a row of `docs/disagreements.md` may say so: which lines that is about is in `rows.rs`.

use std::collections::BTreeMap;
use std::path::Path;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result};
use conformance::{Answer, Compared, Completion, Limits, Outcome, Program, Request, Worker};
use numbers::Random;

use crate::compare::{Engine, with_profile};
use crate::grammar::{Grammar, Writer};
use crate::{json, rows};

const GRAMMAR: &str = include_str!("temporal.txt");
const ZONES: &str = include_str!("zones.txt");
/// What the lines use.
const PRELUDE: &str = include_str!("temporal.js");
const ZONES_PRELUDE: &str = include_str!("zones.js");
const JSON_PRELUDE: &str = include_str!("json.js");

/// What the lines are about.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum About {
    /// Calls, from the grammar.
    Calls,
    /// Every year of `YEARS` in all calendars, and then others.
    Years,
    /// Every change of the clocks in every time zone, which names are the same one, and then calls around these changes.
    Zones,
    /// Texts of JSON, first those of others.
    Json,
}

/// Their names, as the command line has them.
pub const ABOUT: [(&str, About); 4] =
    [("temporal", About::Calls), ("calendars", About::Years), ("zones", About::Zones), ("json", About::Json)];

/// How many lines come from one seed. An engine is asked for all of them at once.
const LINES: usize = 40;

/// What stops a line of ours. Most take some ten thousand steps. The text counts the days between two dates one by one, so a line about ten
/// thousand years takes too many, and is told apart.
const LIMITS: Limits = Limits { steps: 4_000_000, time: Duration::from_secs(120), memory: 4096 };
/// The same for a line about JSON: the texts of others have up to 36,000 characters.
const JSON_LIMITS: Limits = Limits { steps: 100_000_000, ..LIMITS };

/// The calendars but for that of ISO 8601.
pub const CALENDARS: [&str; 15] = [
    "buddhist",
    "chinese",
    "coptic",
    "dangi",
    "ethioaa",
    "ethiopic",
    "gregory",
    "hebrew",
    "indian",
    "islamic-civil",
    "islamic-tbla",
    "islamic-umalqura",
    "japanese",
    "persian",
    "roc",
];

/// The years that are looked at first, each once in every calendar, and those of which some come behind them.
const YEARS: std::ops::RangeInclusive<i64> = -2500..=3500;
const FAR: std::ops::RangeInclusive<i64> = -270_000..=270_000;

/// The times between which all changes of a time zone are looked at first: those before 1970 all, and after it in parts, behind which the rules
/// go on for ever.
const TIMES: [(&str, &str); 8] = [
    ("-271821-04-20T00Z", "1945-01-01T00Z"),
    ("1945-01-01T00Z", "1970-01-01T00Z"),
    ("1970-01-01T00Z", "1995-01-01T00Z"),
    ("1995-01-01T00Z", "2020-01-01T00Z"),
    ("2020-01-01T00Z", "2045-01-01T00Z"),
    ("2045-01-01T00Z", "2067-01-01T00Z"),
    ("2067-01-01T00Z", "2090-01-01T00Z"),
    ("2437-01-01T00Z", "2452-01-01T00Z"),
];
/// How many names one line of `same` looks at (`zones.js`).
const PART: usize = 50;

/// Writes the lines.
struct Lines {
    about: About,
    grammar: Grammar,
    /// The first of the seeds.
    first: u64,
    /// The names of all time zones.
    zones: Vec<String>,
    texts: Option<json::Texts>,
}

/// What the lines are made from that is not here: the names of the time zones, and the texts of JSON.
#[derive(Default)]
pub struct From {
    pub zones: Vec<String>,
    pub texts: Option<json::Texts>,
}

impl Lines {
    /// The lines of a seed.
    fn of(&self, seed: u64) -> Result<Vec<String>> {
        Ok(match &self.texts {
            Some(texts) => self.of_texts(texts, seed)?,
            None => self.of_calls(seed),
        })
    }

    /// The lines about JSON: those of others first, and then new ones.
    fn of_texts(&self, texts: &json::Texts, seed: u64) -> Result<Vec<String>> {
        let mut random = Random(seed);
        let before = usize::try_from(seed - self.first).unwrap_or(usize::MAX).saturating_mul(LINES);
        let line = |at: usize| match texts.kept(before.saturating_add(at)) {
            Some(text) => Ok(json::line(text)),
            None => Ok(json::line(&texts.text(&mut Random(random.bits()))?)),
        };
        (0..LINES).map(line).collect()
    }

    fn of_calls(&self, seed: u64) -> Vec<String> {
        let mut random = Random(seed);
        if self.about == About::Calls {
            let case = |_| Writer::thing(&self.grammar, "case", Random(random.bits())).to_string();
            return (0..LINES).map(case).collect();
        }
        if self.about == About::Zones {
            return self.of_zones(seed, &mut random);
        }
        let mut below = |n: usize| usize::try_from(random.below(n as u64)).unwrap_or(0);
        let before = usize::try_from(seed - self.first).unwrap_or(usize::MAX).saturating_mul(LINES);
        let all = CALENDARS.iter().flat_map(|calendar| YEARS.map(move |year| (*calendar, year)));
        let mut found: Vec<(&str, i64)> = all.skip(before).take(LINES).collect();
        while found.len() < LINES {
            let year = FAR.clone().nth(below(FAR.count())).unwrap_or(0);
            found.push((CALENDARS[below(CALENDARS.len())], year));
        }
        found.iter().map(|(calendar, year)| format!("year('{calendar}', {year})")).collect()
    }

    /// The lines of a seed about time zones: at first what goes through all of them, and then calls, each about one zone or two.
    fn of_zones(&self, seed: u64, random: &mut Random) -> Vec<String> {
        let before = usize::try_from(seed - self.first).unwrap_or(usize::MAX).saturating_mul(LINES);
        let changes = self.zones.iter().flat_map(|zone| {
            TIMES.iter().map(move |(from, until)| format!("changes('{zone}', '{from}', '{until}')"))
        });
        let parts = 0..self.zones.len().div_ceil(PART);
        let same = self
            .zones
            .iter()
            .flat_map(|zone| parts.clone().map(move |part| format!("same('{zone}', {part})")));
        let mut found: Vec<String> = changes.chain(same).skip(before).take(LINES).collect();
        while found.len() < LINES {
            let mut one = || {
                let from: &[_] = if random.below(4) == 0 { &LONG_DAYS } else { &[] };
                let at =
                    usize::try_from(
                        random.below(if from.is_empty() { self.zones.len() } else { from.len() } as u64),
                    );
                from.get(at.unwrap_or(0))
                    .map_or_else(|| self.zones[at.unwrap_or(0)].clone(), |zone| zone.to_string())
            };
            // Most calls are about one zone, whose clocks change between the two times that they speak of.
            let (own, other) = (one(), one());
            let line = Writer::thing(&self.grammar, "case", Random(random.bits())).to_string();
            let mut parts = line.split(ZONE);
            let mut text = parts.next().unwrap_or_default().to_string();
            for part in parts {
                text += if random.below(8) == 0 { &other } else { &own };
                text += part;
            }
            found.push(text);
        }
        found
    }
}

/// The files of the time zone database that have a name in a line of their own. `backzone` is no part of what engines have.
const FILES: [&str; 9] = [
    "africa",
    "antarctica",
    "asia",
    "australasia",
    "europe",
    "northamerica",
    "southamerica",
    "etcetera",
    "backward",
];

/// The names of all zones and links in the files of the time zone database.
pub fn names_of_zones(directory: &Path) -> Result<Vec<String>> {
    let mut names = std::collections::BTreeSet::new();
    for file in FILES {
        let path = directory.join(file);
        let text = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
        for line in text.lines() {
            let mut words = line.split_whitespace();
            match words.next() {
                Some("Zone") => names.extend(words.next().map(str::to_string)),
                Some("Link") => names.extend(words.nth(1).map(str::to_string)),
                _ => {}
            }
        }
    }
    anyhow::ensure!(names.len() > 500, "{} has only {} names", directory.display(), names.len());
    Ok(names.into_iter().collect())
}

/// Zones that crossed the date line, or whose clocks went ahead or back by some hours at once: a day came twice there, or never. Little else goes on
/// for a whole day, so a fourth of the calls are about them.
const LONG_DAYS: [&str; 18] = [
    "America/Juneau",
    "America/Sitka",
    "America/Metlakatla",
    "America/Yakutat",
    "America/Anchorage",
    "America/Nome",
    "America/Adak",
    "Asia/Manila",
    "Pacific/Guam",
    "Pacific/Apia",
    "Pacific/Fakaofo",
    "Pacific/Kiritimati",
    "Pacific/Kanton",
    "Pacific/Kwajalein",
    "Antarctica/Casey",
    "Antarctica/Davis",
    "Antarctica/Vostok",
    "Antarctica/Troll",
];

/// What stands for a time zone in the lines of `zones.txt`.
const ZONE: &str = "ZONE";

/// What came of a line.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Said {
    /// What it printed.
    Line(String),
    /// Something that is not there yet.
    Unsupported(String),
    /// It took too many steps, or too long.
    TooLong,
    /// It ended in another way, which nothing should.
    Ended(String),
}

/// A runner that is asked for lines.
struct Asked<'a> {
    worker: Worker,
    steps: u64,
    /// The file for its programs, and the one with what these use.
    file: &'a Path,
    prelude: &'a str,
    /// How many lines one program has.
    at_once: usize,
}

impl Asked<'_> {
    /// What each line gives. Where a program of more than one does not get to its end, the line that it ended in is asked by itself, and
    /// those behind it after that.
    fn say(&mut self, lines: &[String]) -> Result<Vec<Said>> {
        let mut found: Vec<Said> = Vec::new();
        while found.len() < lines.len() {
            let rest = &lines[found.len()..];
            let some = &rest[..rest.len().min(self.at_once)];
            let (printed, why) = self.ask(some)?;
            found.extend(printed.into_iter().map(Said::Line));
            match why {
                Some(_) if some.len() > 1 => {
                    let (printed, why) = self.ask(&lines[found.len()..=found.len()])?;
                    found.extend(printed.into_iter().map(Said::Line).chain(why));
                }
                why => found.extend(why),
            }
        }
        Ok(found)
    }

    /// Run some lines: what those before its end print, and how it ended when that is not behind the last one.
    fn ask(&mut self, lines: &[String]) -> Result<(Vec<String>, Option<Said>)> {
        let text: String = lines.iter().map(|line| format!("say(() => {line});\n")).collect();
        std::fs::write(self.file, text).with_context(|| format!("writing {}", self.file.display()))?;
        let request = Request {
            test: self.file.to_str().context("a path is not UTF-8")?.to_string(),
            mode: "strict",
            preludes: vec![self.prelude.to_string()],
            steps: self.steps,
            can_block: None,
            parse: false,
        };
        let outcome: Outcome<Answer> = self.worker.ask(&request)?;
        Ok(match outcome {
            Outcome::Answer(answer) => {
                let is_whole = answer.printed.len() == lines.len();
                let what =
                    answer.error.map_or(String::new(), |error| format!("{}: {}", error.name, error.message));
                let why = match answer.completion {
                    Completion::Normal if is_whole => None,
                    Completion::Unsupported => Some(Said::Unsupported(what)),
                    Completion::OutOfSteps | Completion::Limit => Some(Said::TooLong),
                    completion => Some(Said::Ended(format!("{completion:?} {what}"))),
                };
                (answer.printed, why)
            }
            Outcome::OutOfTime | Outcome::OutOfMemory(_) => (Vec::new(), Some(Said::TooLong)),
            Outcome::Broken(why) => (Vec::new(), Some(Said::Ended(why))),
        })
    }
}

/// A line, what the semantics says of it, and what each engine does.
struct Case {
    line: String,
    /// What it says with one profile, or, where each engine has something of its own, with that of each engine in their order.
    ours: Vec<Said>,
    theirs: Vec<(Engine, Said)>,
}

impl Case {
    /// What the semantics says with the profile of the engine at this place.
    fn with_profile(&self, at: usize) -> &Said {
        self.ours.get(at).unwrap_or(&self.ours[0])
    }

    /// The engines that do something else than the semantics with their profile, each with what that says.
    fn differ(&self) -> Vec<(&Said, &(Engine, Said))> {
        let each = self.theirs.iter().enumerate().map(|(at, theirs)| (self.with_profile(at), theirs));
        each.filter(|(ours, (_, theirs))| *ours != theirs).collect()
    }
}

impl Case {
    /// The rows that say why engines do something else with it, one for each of them; nothing when none says so of one. At least one engine
    /// has to do as the semantics does: where none does, the mistake may be ours.
    fn rows(&self, about: About) -> Option<Vec<&'static str>> {
        let differs = self.differ();
        if differs.len() == self.theirs.len() {
            return None;
        }
        let row = |(ours, (engine, theirs)): &(&Said, &(Engine, Said))| match (ours, theirs) {
            (Said::Line(ours), Said::Line(theirs)) => {
                rows::known(about, engine.profile, &self.line, ours, theirs)
            }
            _ => None,
        };
        differs.iter().map(row).collect()
    }
}

/// What a line calls: the last call that is in no other one.
fn called(line: &str) -> String {
    let (mut depth, mut quote, mut name, mut last) = (0usize, None, String::new(), String::new());
    for c in line.chars() {
        match (quote, c) {
            (Some(open), _) if c == open => quote = None,
            (Some(_), _) => {}
            (None, '\'' | '"' | '`') => quote = Some(c),
            (None, '(' | '{' | '[') => {
                if depth == 0 && c == '(' {
                    last = std::mem::take(&mut name);
                }
                depth += 1;
            }
            (None, ')' | '}' | ']') => depth = depth.saturating_sub(1),
            (None, _) if depth > 0 => {}
            (None, _) if c.is_ascii_alphanumeric() => name.push(c),
            (None, _) => name.clear(),
        }
    }
    last
}

/// What came of all lines.
#[derive(Default)]
struct Tally {
    /// Those that all have answered.
    cases: usize,
    /// Those that no answer came for in time, by what they call: whatever is said of the others is not said of them.
    too_long: BTreeMap<String, usize>,
    unsupported: BTreeMap<String, usize>,
    /// How often an engine did something else as a row says, by the name of that.
    known: BTreeMap<&'static str, usize>,
    different: Vec<Case>,
}

impl Tally {
    fn add(&mut self, about: About, case: Case) {
        for ours in &case.ours {
            match ours {
                Said::Unsupported(what) => return *self.unsupported.entry(what.clone()).or_default() += 1,
                Said::TooLong => return *self.too_long.entry(called(&case.line)).or_default() += 1,
                Said::Line(_) | Said::Ended(_) => {}
            }
        }
        self.cases += 1;
        if case.differ().is_empty() {
            return;
        }
        match case.rows(about) {
            Some(rows) => rows.into_iter().for_each(|row| *self.known.entry(row).or_default() += 1),
            None => self.different.push(case),
        }
    }
}

/// How many lines that differ are shown.
const SHOWN: usize = 30;

/// Ask for new lines until the time is over, all engines and the semantics; whether nothing differs that no row says. What does is in
/// `directory`, each as a program by itself.
pub fn search(
    about: About,
    (ours, engines): (&Program, &[(Engine, Program)]),
    (directory, from): (&Path, From),
    (first, seconds, jobs): (u64, u64, usize),
) -> Result<bool> {
    let work = directory.join("work");
    let prelude = work.join("temporal.js");
    let From { zones, texts } = from;
    let text = prelude_of(about, &zones);
    std::fs::write(&prelude, &text).with_context(|| format!("writing {}", prelude.display()))?;
    let prelude = prelude.to_str().context("a path is not UTF-8")?;
    let grammar = Grammar::read(if about == About::Zones { ZONES } else { GRAMMAR })?;
    let lines = Lines { about, grammar, first, zones, texts };
    let limits = if about == About::Json { JSON_LIMITS } else { LIMITS };
    let (next, tally, started) = (AtomicU64::new(first), Mutex::<Tally>::default(), Instant::now());
    let look = |thread: usize| -> Result<()> {
        let file = work.join(format!("{thread}.js"));
        let asked = |program: Program, at_once: usize| Asked {
            worker: Worker::new(program, limits),
            steps: limits.steps,
            file: &file,
            prelude,
            at_once,
        };
        let mut ours: Vec<Asked<'_>> =
            engines.iter().map(|(engine, _)| asked(with_profile(ours, engine.profile), 1)).collect();
        let mut all: Vec<(Engine, Asked<'_>)> =
            engines.iter().map(|(engine, program)| (*engine, asked(program.clone(), LINES))).collect();
        while started.elapsed() < Duration::from_secs(seconds) {
            let seed = next.fetch_add(1, Ordering::Relaxed);
            let lines = lines.of(seed)?;
            let case = |line: &String| Case { line: line.clone(), ours: Vec::new(), theirs: Vec::new() };
            let mut cases: Vec<Case> = lines.iter().map(case).collect();
            let turn = usize::try_from(seed).unwrap_or(0) % ours.len();
            for (at, asked) in ours.iter_mut().enumerate() {
                if about == About::Zones || at == turn {
                    let said = asked.say(&lines)?;
                    cases.iter_mut().zip(said).for_each(|(case, said)| case.ours.push(said));
                }
            }
            for (engine, asked) in &mut all {
                let said = asked.say(&lines)?;
                cases.iter_mut().zip(said).for_each(|(case, said)| case.theirs.push((*engine, said)));
            }
            let mut tally = tally.lock().expect("no thread panicked");
            cases.into_iter().for_each(|case| tally.add(about, case));
        }
        Ok(())
    };
    std::thread::scope(|scope| {
        let look = &look;
        let threads: Vec<_> = (0..jobs.max(1)).map(|thread| scope.spawn(move || look(thread))).collect();
        threads.into_iter().try_for_each(|thread| thread.join().expect("no thread panicked"))
    })?;
    let last = next.load(Ordering::Relaxed).saturating_sub(1);
    println!("seeds {first} to {last}, in {} s", started.elapsed().as_secs());
    report(tally.into_inner().expect("no thread panicked"), directory, &text)
}

/// What runs before the lines.
fn prelude_of(about: About, zones: &[String]) -> String {
    match about {
        About::Calls | About::Years => return PRELUDE.to_string(),
        About::Json => return format!("{PRELUDE}{JSON_PRELUDE}"),
        About::Zones => {}
    }
    let names: Vec<String> = zones.iter().map(|zone| format!("'{zone}'")).collect();
    format!("{PRELUDE}{ZONES_PRELUDE}\nvar names = [{}];\n", names.join(", "))
}

/// Say what came of it.
fn report(mut tally: Tally, directory: &Path, prelude: &str) -> Result<bool> {
    let differ = tally.different.len();
    let named = tally.known.iter().map(|(row, count)| (*row, *count));
    Compared::of(Path::new("."), (tally.cases, differ), named)?.say()?;
    let known: usize = tally.known.values().sum();
    let not_there: usize = tally.unsupported.values().sum();
    println!(
        "{} lines in all engines and here: {differ} differ, and {known} times one engine did what a row of the disagreements says; {not_there} \
         more need what is not there yet, and {} took too long",
        tally.cases,
        tally.too_long.values().sum::<usize>()
    );
    for (call, count) in &tally.too_long {
        println!("  {count} of `{call}` took too long");
    }
    for (row, count) in &tally.known {
        println!("  {count} as `{row}` says");
    }
    for (what, count) in &tally.unsupported {
        println!("  {count} need {what}");
    }
    tally.different.sort_by_key(|case| case.line.len());
    for (i, case) in tally.different.iter().enumerate() {
        let (line, file) = (&case.line, directory.join(format!("{i}.js")));
        let mut said = String::new();
        let mut last = None;
        for (ours, (engine, own)) in case.differ() {
            if last != Some(ours) {
                said += &format!("  {:<16}{ours:?}\n", "the semantics:");
                last = Some(ours);
            }
            said += &format!("  {:<16}{own:?}\n", format!("{}:", engine.name));
        }
        let text = format!("// mode: strict\n{prelude}\nsay(() => {line});\n/*\n{said}*/\n");
        std::fs::write(&file, text).with_context(|| format!("writing {}", file.display()))?;
        if i < SHOWN {
            print!("\n{line}: {}\n{said}", file.display());
        }
    }
    Ok(differ == 0)
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::*;

    fn lines(about: About) -> Lines {
        let grammar = Grammar::read(if about == About::Zones { ZONES } else { GRAMMAR }).unwrap();
        let zones = ["Asia/Gaza", "Europe/Paris", "UTC"].map(str::to_string).to_vec();
        Lines { about, grammar, first: 5, zones, texts: None }
    }

    /// spec 004 FR6: the same seed writes the same calls, another seed others, and every kind of call comes up.
    #[test]
    fn calls_depend_on_the_seed_only() {
        let calls = lines(About::Calls);
        assert_eq!(calls.of_calls(7), calls.of_calls(7));
        let all: BTreeSet<String> = (0..50).flat_map(|seed| calls.of_calls(seed)).collect();
        assert!(all.len() > 1900, "{} calls of 2000 are different", all.len());
        for word in
            ["add", "subtract", "until", "since", "with", "from", "round", "total", "toString", "compare"]
        {
            assert!(all.iter().any(|call| call.contains(&format!("{word}("))), "no call of {word}");
        }
        assert!(all.iter().all(|call| !call.contains('$') && call.len() < 1000));
    }

    /// spec 004 FR6, spec 006 FR16: every year from -2500 to 3500 comes up once in each of the fifteen calendars, and then others.
    #[test]
    fn every_year_is_looked_at_once() {
        let years = lines(About::Years);
        let seeds = (CALENDARS.len() * YEARS.count()).div_ceil(LINES) as u64;
        let all: Vec<String> = (5..5 + seeds).flat_map(|seed| years.of_calls(seed)).collect();
        let first: BTreeSet<&String> = all.iter().take(90_015).collect();
        assert_eq!(first.len(), 90_015);
        for (calendar, year) in [("buddhist", -2500), ("roc", 3500), ("hebrew", 0)] {
            assert!(first.contains(&format!("year('{calendar}', {year})")));
        }
        assert_eq!(years.of_calls(5 + seeds).len(), LINES);
    }

    /// spec 002 FR13, spec 004 FR6: lines that took too long are told by what they call.
    #[test]
    fn a_line_is_known_by_its_last_call() {
        for (line, call) in [
            ("near('UTC', '2026-01-01T00Z', 0n)", "near"),
            ("near('UTC', 'a) .b(', 1n).until(near('UTC', 'x', 0n), { largestUnit: 'day' })", "until"),
            (
                "Temporal.Duration.from({ days: 1 }).total({ unit: 'day', relativeTo: day('roc', '2026-01-01') })",
                "total",
            ),
            ("several(near('UTC', 'x', 0n), 'offset')", "several"),
        ] {
            assert_eq!(called(line), call, "{line}");
        }
    }

    /// spec 004 FR6, spec 006 FR16: every name has a line for each of the times, and one for each part of the names, before the calls begin.
    #[test]
    fn every_change_and_name_comes_first() {
        let zones = lines(About::Zones);
        let all: Vec<String> = (5..6).flat_map(|seed| zones.of_calls(seed)).collect();
        assert_eq!(all.iter().filter(|line| line.starts_with("changes(")).count(), 3 * TIMES.len());
        assert_eq!(all.iter().filter(|line| line.starts_with("same(")).count(), 3);
        assert!(all[3 * TIMES.len() + 3..].iter().all(|line| !line.contains(ZONE) && !line.contains('$')));
    }

    /// spec 004 FR6, FR26, spec 006 FR16: a row explains what an engine does only where another one does as the semantics.
    #[test]
    fn a_row_needs_an_engine_that_agrees() {
        let [v8, spidermonkey, javascriptcore] =
            ["v8", "spidermonkey", "javascriptcore"].map(|profile| Engine { name: profile, profile });
        let case = |theirs: [&str; 3]| Case {
            line: "year('chinese', 1954)".to_string(),
            ours: vec![Said::Line("a".to_string())],
            theirs: [v8, spidermonkey, javascriptcore]
                .into_iter()
                .zip(theirs.map(|text| Said::Line(text.to_string())))
                .collect(),
        };
        assert_eq!(case(["a", "a", "b"]).rows(About::Years), Some(vec!["temporal-published-years"]));
        assert_eq!(case(["b", "b", "b"]).rows(About::Years), None);
        assert_eq!(case(["b", "a", "b"]).rows(About::Years), None);
    }
}
