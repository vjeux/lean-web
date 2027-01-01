//! Cases that are a line each (spec 004 FR6, spec 006 FR16): calls of Temporal, which `temporal.txt` writes, the years of its calendars,
//! what it knows of time zones, with calls around the changes of their clocks, which `zones.txt` writes, and texts of JSON (`json.rs`). All engines say what comes of a line,
//! and so does the semantics, with the profile of each of them in turn: no profile has a Temporal of its own. But each has time zones of its
//! own, those of its engine's version of the database, and choices about the texts of a locale (`locales.rs`), and some functions that the others have not (`builtins.rs`), so for these every engine is held against its own profile.
//! Where an engine does something else, a row of `docs/disagreements.md` may say so: which lines that is about is in `rows.rs`.

use std::collections::BTreeMap;
use std::fs::File;
use std::io::Write as _;
use std::path::Path;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result};
use conformance::{Answer, Compared, Completion, Limits, Outcome, Program, Request, Worker};
use numbers::Random;

use crate::compare::{Engine, Ours};
use crate::grammar::{Grammar, Writer};
use crate::locales::Locales;
use crate::{builtin_rows, builtins, json, locale_rows, rows};

const GRAMMAR: &str = include_str!("temporal.txt");
const ZONES: &str = include_str!("zones.txt");
/// What the lines use.
const PRELUDE: &str = include_str!("temporal.js");
const ZONES_PRELUDE: &str = include_str!("zones.js");
const JSON_PRELUDE: &str = include_str!("json.js");
const LOCALES_PRELUDE: &str = include_str!("locales.js");
const BUILTINS_PRELUDE: &str = include_str!("builtins.js");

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
    /// What is written in every locale: each name of its data once, and then others.
    Locales,
    /// Calls of every built-in function, with every operand that it can have, and then others.
    BuiltIns,
}

/// Their names, as the command line has them.
pub const ABOUT: [(&str, About); 6] = [
    ("temporal", About::Calls),
    ("calendars", About::Years),
    ("zones", About::Zones),
    ("json", About::Json),
    ("locales", About::Locales),
    ("builtins", About::BuiltIns),
];

/// How many lines come from one seed. An engine is asked for all of them at once.
const LINES: usize = 40;
/// The same for lines about built-in functions, of which one can take as long as a thousand others.
const LINES_OF_BUILTINS: usize = 10;
/// The same of lines about locales, for each of which the semantics is asked with the profile of each engine, and takes seconds. A new runner takes half a second.
const LINES_OF_LOCALES: usize = 8;

/// What stops a line of ours. Most take some ten thousand steps. The text counts the days between two dates one by one, so a line about ten
/// thousand years takes too many, and is told apart.
const LIMITS: Limits = Limits { steps: 4_000_000, time: Duration::from_secs(120), memory: 4096 };
/// The same for a line about the words of a time zone, which writes two hundred texts.
const ZONES_LIMITS: Limits = Limits { steps: 40_000_000, ..LIMITS };
/// The same for a line about JSON: the texts of others have up to 36,000 characters.
const JSON_LIMITS: Limits = Limits { steps: 100_000_000, ..LIMITS };
/// The same for a line about a locale, which writes a hundred texts and more. What is read of the locale data stays with the runner.
const LOCALES_LIMITS: Limits = Limits { steps: 40_000_000, ..LIMITS };
/// The same for a line about a built-in function, which makes its call a hundred times and more.
const BUILTINS_LIMITS: Limits = Limits { steps: 60_000_000, ..LIMITS };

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
    locales: Option<Locales>,
    table: Option<builtins::Table>,
}

/// What the lines are made from that is not here: the names of the time zones, the texts of JSON, and the locale data.
#[derive(Default)]
pub struct From {
    pub zones: Vec<String>,
    pub texts: Option<json::Texts>,
    pub locales: Option<Locales>,
}

impl Lines {
    /// The lines of a seed.
    fn of(&self, seed: u64) -> Result<Vec<String>> {
        if let Some(texts) = &self.texts {
            return self.of_texts(texts, seed);
        }
        if let Some(locales) = &self.locales {
            let (mut random, before) = (Random(seed), self.before(seed) / LINES * LINES_OF_LOCALES);
            let line = |at: usize| locales.line(before.saturating_add(at), &mut random);
            return Ok((0..LINES_OF_LOCALES).map(line).collect());
        }
        if let Some(table) = &self.table {
            let (mut random, before) = (Random(seed), self.before(seed) / LINES * LINES_OF_BUILTINS);
            let line = |at: usize| table.line(before.saturating_add(at), &mut random);
            return Ok((0..LINES_OF_BUILTINS).map(line).collect());
        }
        Ok(self.of_calls(seed))
    }

    /// How many lines the seeds before this one have.
    fn before(&self, seed: u64) -> usize {
        usize::try_from(seed - self.first).unwrap_or(usize::MAX).saturating_mul(LINES)
    }

    /// The lines about JSON: those of others first, and then new ones.
    fn of_texts(&self, texts: &json::Texts, seed: u64) -> Result<Vec<String>> {
        let mut random = Random(seed);
        let before = self.before(seed);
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
        let before = self.before(seed);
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
        let before = self.before(seed);
        let changes = self.zones.iter().flat_map(|zone| {
            TIMES.iter().map(move |(from, until)| format!("changes('{zone}', '{from}', '{until}')"))
        });
        let parts = 0..self.zones.len().div_ceil(PART);
        let same = self
            .zones
            .iter()
            .flat_map(|zone| parts.clone().map(move |part| format!("same('{zone}', {part})")));
        // What ECMA-402 has of them: the words of a formatter, and the lists.
        let words = self.zones.iter().map(|zone| format!("words('{zone}')"));
        let listed = (0..=self.zones.len() / PART).map(|part| format!("listed({part})"));
        let regions = ('A'..='Z').map(|first| format!("ofRegions('{first}')"));
        let all = words.chain(listed).chain(regions).chain(changes).chain(same);
        let mut found: Vec<String> = all.skip(before).take(LINES).collect();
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

/// The names of all zones and links in the files of the time zone database, and in the file that ICU has beside them.
pub fn names_of_zones(directory: &Path, icu: &Path) -> Result<Vec<String>> {
    let mut names = std::collections::BTreeSet::new();
    for path in FILES.iter().map(|file| directory.join(file)).chain([icu.to_path_buf()]) {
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

impl Said {
    /// What it printed, and nothing of one that printed nothing.
    fn text(&self) -> &str {
        match self {
            Said::Line(text) => text,
            Said::Unsupported(_) | Said::TooLong | Said::Ended(_) => "",
        }
    }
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
    /// Which of its texts this is, by its label, when each of them is a case of its own (`Case::texts`).
    label: Option<String>,
    /// What it says with one profile, or, where each engine has something of its own, with that of each engine in their order.
    ours: Vec<Said>,
    theirs: Vec<(Engine, Said)>,
}

/// What an engine says instead of a text when it has not the locale (`locales.js`).
const WITHOUT: &str = "without this locale";

impl Case {
    /// A case for each text of a line about a locale, without the engines that have not the locale where the semantics hasn't it either: one that is there for one of the two alone is a difference like any other. Where one says
    /// something else than texts with these labels, it stays whole.
    fn texts(self) -> Vec<Case> {
        let split = |said: &Said| -> Option<Vec<(String, String)>> {
            let Said::Line(line) = said else { return None };
            let owned = |(label, text): (&str, &str)| (label.to_string(), text.to_string());
            line.split(" ¦ ").map(|text| text.split_once(": ").map(owned)).collect()
        };
        let ours: Option<Vec<_>> = self.ours.iter().map(split).collect();
        let theirs: Option<Vec<_>> = self.theirs.iter().map(|(_, said)| split(said)).collect();
        let (Some(ours), Some(theirs)) = (ours, theirs) else { return vec![self] };
        let labels = |texts: &Vec<(String, String)>| -> Vec<String> {
            texts.iter().map(|(label, _)| label.clone()).collect()
        };
        let own = labels(&ours[0]);
        if ours.len() != theirs.len() || ours.iter().chain(&theirs).any(|texts| labels(texts) != own) {
            return vec![self];
        }
        let text = |at: usize, label: String| -> Case {
            let has = |engine: &usize| theirs[*engine][at].1 != WITHOUT || ours[*engine][at].1 != WITHOUT;
            let said = |texts: &Vec<(String, String)>| Said::Line(texts[at].1.clone());
            let engines: Vec<usize> = (0..theirs.len()).filter(has).collect();
            Case {
                line: self.line.clone(),
                label: Some(label),
                ours: engines.iter().map(|engine| said(&ours[*engine])).collect(),
                theirs: engines
                    .iter()
                    .map(|engine| (self.theirs[*engine].0, said(&theirs[*engine])))
                    .collect(),
            }
        };
        own.into_iter().enumerate().map(|(at, label)| text(at, label)).collect()
    }

    /// What was asked for, as far as it is not about one name or one day: the call, and the last word of the label.
    fn kind(&self) -> String {
        let label = self.label.as_ref().and_then(|label| label.rsplit(' ').next()).unwrap_or_default();
        format!("{} {label}", called(&self.line))
    }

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
    /// The rows that say why engines do something else with it, at least one for each of them; nothing when none says so of one. At least one engine
    /// has to do as the semantics does: where none does, the mistake may be ours. A row about locales says what an engine makes of what the semantics says, so there every engine can have one.
    fn rows(&self, about: About) -> Option<Vec<&'static str>> {
        let differs = self.differ();
        if differs.len() == self.theirs.len() && !matches!(about, About::Locales | About::BuiltIns) {
            return None;
        }
        let of = |(ours, (engine, theirs)): &(&Said, &(Engine, Said))| match (ours, theirs) {
            (Said::Line(ours), Said::Line(theirs)) => match &self.label {
                Some(label) => {
                    let line = &self.line;
                    locale_rows::known(&locale_rows::Text {
                        engine: engine.profile,
                        line,
                        label,
                        ours,
                        theirs,
                    })
                    .map(|row| vec![row])
                }
                None if about == About::BuiltIns => {
                    builtin_rows::known(engine.profile, &self.line, ours, theirs)
                }
                None => rows::known(about, engine.profile, &self.line, ours, theirs).map(|row| vec![row]),
            },
            _ => None,
        };
        Some(differs.iter().map(of).collect::<Option<Vec<_>>>()?.concat())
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

/// What came of all lines, and the file that every text of a locale goes to as soon as it is found to differ, so that a run that is stopped has left them.
#[derive(Default)]
struct Tally {
    /// Those that all have answered.
    cases: usize,
    /// Of the texts of a locale, those that none, one, two and all three of the engines have: where none has it, nothing was compared.
    by_engines: [usize; 4],
    /// Those of all three engines that these write alike, whatever is said here.
    alike: usize,
    /// Those that no answer came for in time, by what they call: whatever is said of the others is not said of them.
    too_long: BTreeMap<String, usize>,
    unsupported: BTreeMap<String, usize>,
    /// How often an engine did something else as a row says, by the name of that.
    known: BTreeMap<&'static str, usize>,
    /// Those that differ and have a row for every engine that does something else.
    explained: usize,
    different: Vec<Case>,
    found: Option<Found>,
}

/// The files of a run about locales: the texts that differ, and the lines that all have answered.
struct Found {
    texts: File,
    asked: File,
}

impl Found {
    fn new(directory: &Path) -> Result<Found> {
        let create = |name: &str| {
            let file = directory.join(name);
            File::create(&file).with_context(|| format!("writing {}", file.display()))
        };
        Ok(Found { texts: create(TEXTS)?, asked: create("asked.txt")? })
    }

    /// A text that an engine writes otherwise: what was asked, the row that says why, if one does, the engine, and both texts.
    fn text(&mut self, case: &Case, row: Option<&str>) -> Result<()> {
        let label = case.label.as_deref().unwrap_or_default();
        for (ours, (engine, theirs)) in case.differ() {
            let row = row.unwrap_or("new");
            let (ours, theirs) = (ours.text(), theirs.text());
            writeln!(self.texts, "{}\t{label}\t{row}\t{}\t{ours}\t{theirs}", case.line, engine.name)?;
        }
        Ok(())
    }
}

/// The file with the texts that differ.
const TEXTS: &str = "texts.txt";

impl Tally {
    /// What came of the texts of some lines.
    fn add_all(&mut self, about: About, lines: &[String], cases: Vec<Case>) -> Result<()> {
        cases.into_iter().try_for_each(|case| self.add(about, case))?;
        if let Some(found) = &mut self.found {
            lines.iter().try_for_each(|line| writeln!(found.asked, "{line}"))?;
        }
        Ok(())
    }

    /// Leave out the engines with whose profile the semantics has not yet what the line asks for, such as the last digits of `Math.sin`. The others are compared.
    fn leave_out(&mut self, case: &mut Case) {
        let is_there = |said: &Said| !matches!(said, Said::Unsupported(_));
        let kept: Vec<bool> = case.ours.iter().map(is_there).collect();
        for (ours, (engine, _)) in case.ours.iter().zip(&case.theirs) {
            if let Said::Unsupported(what) = ours {
                *self.unsupported.entry(format!("{what} ({})", engine.profile)).or_default() += 1;
            }
        }
        let (mut ours, mut theirs) = (kept.iter(), kept.iter());
        case.ours.retain(|_| ours.next().copied().unwrap_or(true));
        case.theirs.retain(|_| theirs.next().copied().unwrap_or(true));
    }

    fn add(&mut self, about: About, mut case: Case) -> Result<()> {
        if about == About::BuiltIns {
            self.leave_out(&mut case);
            if case.theirs.is_empty() {
                return Ok(());
            }
        }
        for ours in &case.ours {
            match ours {
                Said::Unsupported(what) => {
                    *self.unsupported.entry(what.clone()).or_default() += 1;
                    return Ok(());
                }
                Said::TooLong => {
                    *self.too_long.entry(called(&case.line)).or_default() += 1;
                    return Ok(());
                }
                Said::Line(_) | Said::Ended(_) => {}
            }
        }
        self.by_engines[case.theirs.len().min(3)] += 1;
        if case.theirs.is_empty() {
            return Ok(());
        }
        self.cases += 1;
        let is_alike = case.theirs.iter().all(|(_, said)| *said == case.theirs[0].1);
        self.alike += usize::from(case.theirs.len() == 3 && is_alike);
        if case.differ().is_empty() {
            return Ok(());
        }
        let rows = case.rows(about);
        if let Some(found) = &mut self.found {
            found.text(&case, rows.as_ref().and_then(|rows| rows.first().copied()))?;
        }
        match rows {
            Some(rows) => {
                self.explained += 1;
                rows.into_iter().for_each(|row| *self.known.entry(row).or_default() += 1);
            }
            None => self.different.push(case),
        }
        Ok(())
    }
}

/// How many lines that differ are shown.
const SHOWN: usize = 30;

/// Ask for new lines until the time is over, all engines and the semantics; whether nothing differs that no row says. What does is in
/// `directory`, each as a program by itself.
pub fn search(
    about: About,
    (ours, engines): (&Ours, &[(Engine, Program)]),
    (directory, from): (&Path, From),
    (first, seconds, jobs): (u64, u64, usize),
) -> Result<bool> {
    let work = directory.join("work");
    let prelude = work.join("temporal.js");
    let From { zones, texts, locales } = from;
    let text = prelude_of(about, &zones);
    std::fs::write(&prelude, &text).with_context(|| format!("writing {}", prelude.display()))?;
    let prelude = prelude.to_str().context("a path is not UTF-8")?;
    let grammar = Grammar::read(if about == About::Zones { ZONES } else { GRAMMAR })?;
    let table = if about == About::BuiltIns { Some(builtins::Table::load()?) } else { None };
    let lines = Lines { about, grammar, first, zones, texts, locales, table };
    let limits = match about {
        About::Json => JSON_LIMITS,
        About::Locales => LOCALES_LIMITS,
        About::BuiltIns => BUILTINS_LIMITS,
        About::Zones => ZONES_LIMITS,
        _ => LIMITS,
    };
    // Each engine brings its own time zones, what it chooses for a locale, and the functions that it has.
    let has_own = matches!(about, About::Zones | About::Locales | About::BuiltIns);
    // A runner keeps every locale that it has read, so its memory grows as long as it runs. A thread has one at a time for these lines: it asks it for some of them with one profile, ends it, and does so with the next profile.
    let is_one_at_a_time = about == About::Locales;
    let found = if is_one_at_a_time { Some(Found::new(directory)?) } else { None };
    let (next, started) = (AtomicU64::new(first), Instant::now());
    let tally = Mutex::new(Tally { found, ..Tally::default() });
    let look = |thread: usize| -> Result<()> {
        let file = work.join(format!("{thread}.js"));
        let asked = |program: Program, at_once: usize| Asked {
            worker: Worker::new(program, limits),
            steps: limits.steps,
            file: &file,
            prelude,
            at_once,
        };
        let new = |engine: &Engine| asked(ours.with_profile(engine.profile), 1);
        let mut ours: Vec<Asked<'_>> = engines.iter().map(|(engine, _)| new(engine)).collect();
        let mut all: Vec<(Engine, Asked<'_>)> =
            engines.iter().map(|(engine, program)| (*engine, asked(program.clone(), LINES))).collect();
        while started.elapsed() < Duration::from_secs(seconds) {
            let seed = next.fetch_add(1, Ordering::Relaxed);
            let lines = lines.of(seed)?;
            let case = |line: &String| Case {
                line: line.clone(),
                label: None,
                ours: Vec::new(),
                theirs: Vec::new(),
            };
            let mut cases: Vec<Case> = lines.iter().map(case).collect();
            let turn = usize::try_from(seed).unwrap_or(0) % ours.len();
            for (at, asked) in ours.iter_mut().enumerate() {
                if has_own || at == turn {
                    let said = asked.say(&lines)?;
                    cases.iter_mut().zip(said).for_each(|(case, said)| case.ours.push(said));
                    if is_one_at_a_time {
                        *asked = new(&engines[at].0);
                    }
                }
            }
            for (engine, asked) in &mut all {
                let said = asked.say(&lines)?;
                cases.iter_mut().zip(said).for_each(|(case, said)| case.theirs.push((*engine, said)));
            }
            if about == About::Locales {
                cases = cases.into_iter().flat_map(Case::texts).collect();
            }
            tally.lock().expect("no thread panicked").add_all(about, &lines, cases)?;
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
    if let Some(table) = &lines.table {
        let asked = usize::try_from(last + 1 - first).unwrap_or(usize::MAX).saturating_mul(LINES_OF_BUILTINS);
        println!(
            "{} of the {} lines that go through every way of each operand were asked, and {} more",
            asked.min(table.kept()),
            table.kept(),
            asked.saturating_sub(table.kept())
        );
    }
    if let Some(locales) = &lines.locales {
        let asked = usize::try_from(last + 1 - first).unwrap_or(usize::MAX).saturating_mul(LINES_OF_LOCALES);
        let kept = locales.kept();
        println!(
            "{} of the {kept} lines that go through every locale of the data were asked, and {} more",
            asked.min(kept),
            asked.saturating_sub(kept)
        );
    }
    report(tally.into_inner().expect("no thread panicked"), directory, &text)
}

/// What runs before the lines.
fn prelude_of(about: About, zones: &[String]) -> String {
    match about {
        About::Calls | About::Years => return PRELUDE.to_string(),
        About::Json => return format!("{PRELUDE}{JSON_PRELUDE}"),
        About::Locales => return format!("{PRELUDE}{LOCALES_PRELUDE}"),
        About::BuiltIns => return BUILTINS_PRELUDE.to_string(),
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
    if tally.found.is_some() {
        let [none, one, two, three] = tally.by_engines;
        println!(
            "{} of these texts are the same here with the profile of each engine, {} differ with a row for every engine that writes something else, and \
             {differ} without; {three} are in all three engines, which write {} of them alike, {two} in two, {one} in one, and {none} more in none",
            tally.cases - tally.explained - differ,
            tally.explained,
            tally.alike
        );
    }
    for (call, count) in &tally.too_long {
        println!("  {count} of `{call}` took too long");
    }
    for (row, count) in &tally.known {
        println!("  {count} as `{row}` says");
    }
    for (what, count) in &tally.unsupported {
        println!("  {count} need {what}");
    }
    if tally.different.iter().any(|case| case.label.is_some()) {
        return report_texts(&tally.different, (directory, prelude));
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

/// What is said of texts that differ without a row that says why: how many by what was asked for and by which engines say something else, with one of each kind as a program. All of them are in one file, which was written as they were found, with
/// those that a row explains.
fn report_texts(different: &[Case], (directory, prelude): (&Path, &str)) -> Result<bool> {
    let mut kinds: BTreeMap<(String, Vec<&str>), Vec<&Case>> = BTreeMap::new();
    for case in different {
        let engines: Vec<&str> = case.differ().iter().map(|(_, (engine, _))| engine.name).collect();
        kinds.entry((case.kind(), engines)).or_default().push(case);
    }
    println!("all of them, and those that a row explains: {}", directory.join(TEXTS).display());
    let mut kinds: Vec<_> = kinds.into_iter().collect();
    kinds.sort_by_key(|(_, cases)| std::cmp::Reverse(cases.len()));
    for (i, ((kind, engines), cases)) in kinds.iter().enumerate() {
        let (case, file) = (cases[0], directory.join(format!("{i}.js")));
        let mut said = String::new();
        for (ours, (engine, theirs)) in case.differ() {
            said += &format!("  here {}, {} {}\n", ours.text(), engine.name, theirs.text());
        }
        let text = format!("// mode: strict\n{prelude}\nsay(() => {});\n/*\n{said}*/\n", case.line);
        std::fs::write(&file, text).with_context(|| format!("writing {}", file.display()))?;
        println!("\n{} of `{kind}`: {}; {}", cases.len(), engines.join(", "), file.display());
        print!("{} {}\n{said}", case.line, case.label.as_deref().unwrap_or_default());
    }
    Ok(false)
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::*;

    fn lines(about: About) -> Lines {
        let grammar = Grammar::read(if about == About::Zones { ZONES } else { GRAMMAR }).unwrap();
        let zones = ["Asia/Gaza", "Europe/Paris", "UTC"].map(str::to_string).to_vec();
        Lines { about, grammar, first: 5, zones, texts: None, locales: None, table: None }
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

    /// spec 004 FR6, spec 006 FR16, spec 017 FR12: every name has a line for the words of a formatter, one for each of the times, and one for each part of the names, and the lists that engines give have theirs, before the calls begin.
    #[test]
    fn every_change_and_name_comes_first() {
        let zones = lines(About::Zones);
        let all: Vec<String> = (5..8).flat_map(|seed| zones.of_calls(seed)).collect();
        let count = |begin: &str| all.iter().filter(|line| line.starts_with(begin)).count();
        let first =
            [count("words("), count("listed("), count("ofRegions("), count("changes("), count("same(")];
        assert_eq!(first, [3, 1, 26, 3 * TIMES.len(), 3]);
        let first: usize = first.iter().sum();
        let left: Vec<&String> = all[first..]
            .iter()
            .filter(|line| line.contains(ZONE) || line.replace("${", "").contains('$'))
            .collect();
        assert!(left.is_empty(), "{left:?}");
    }

    /// spec 004 FR6, spec 017 FR12: the names are those of zones and links, in the files of the database and in that of ICU, each once.
    #[test]
    fn names_of_zones_are_from_both() {
        let directory = std::env::temp_dir().join(format!("lean-web-zones-{}", std::process::id()));
        std::fs::create_dir_all(&directory).unwrap();
        let many: String = (0..600).map(|n| format!("Link\tA/B\tC/{n}\n")).collect();
        for file in FILES {
            let own =
                if file == "asia" { &many[..] } else { "Zone A/B 1 - CET\n\t1 EU CE%sT\n# Zone D 0 - X\n" };
            std::fs::write(directory.join(file), own).unwrap();
        }
        let icu = directory.join("icuzones");
        std::fs::write(&icu, "Zone SystemV/X 0 - X\nLink A/B C/7\n#Link A/B Y\n").unwrap();
        let names = names_of_zones(&directory, &icu).unwrap();
        assert_eq!(names.len(), 602);
        assert!(["A/B", "C/7", "SystemV/X"].iter().all(|name| names.contains(&name.to_string())));
        std::fs::write(&icu, "").unwrap();
        assert_eq!(names_of_zones(&directory, &icu).unwrap().len(), 601);
        std::fs::remove_dir_all(&directory).unwrap();
    }

    /// spec 004 FR6, FR26, spec 006 FR16: a row explains what an engine does only where another one does as the semantics.
    #[test]
    fn a_row_needs_an_engine_that_agrees() {
        let [v8, spidermonkey, javascriptcore] =
            ["v8", "spidermonkey", "javascriptcore"].map(|profile| Engine { name: profile, profile });
        let case = |theirs: [&str; 3]| Case {
            line: "year('chinese', 1954)".to_string(),
            label: None,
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

    /// spec 004 FR6, spec 017 FR4: each text of a line about a locale is a case of its own, held against what the semantics says with the profile of its engine; an engine without the locale says nothing about it.
    #[test]
    fn a_line_about_a_locale_has_many_texts() {
        let engines =
            ["v8", "spidermonkey", "javascriptcore"].map(|profile| Engine { name: profile, profile });
        let case = |ours: [&str; 3], theirs: [&str; 3]| Case {
            line: "range('de', 'gregory', 0, 1)".to_string(),
            label: None,
            ours: ours.map(|text| Said::Line(text.to_string())).to_vec(),
            theirs: engines.into_iter().zip(theirs.map(|text| Said::Line(text.to_string()))).collect(),
        };
        let own = "full: tammi–touko ¦ day: 1: 2";
        let without = format!("full: {WITHOUT} ¦ day: {WITHOUT}");
        let texts = case([own, own, &without], [own, "full: tammi–toukokuu ¦ day: 1: 3", &without]).texts();
        assert_eq!(texts.iter().map(Case::kind).collect::<Vec<_>>(), ["range full", "range day"]);
        assert_eq!(texts.iter().map(|text| text.theirs.len()).collect::<Vec<_>>(), [2, 2]);
        assert_eq!(texts[0].rows(About::Locales), Some(vec!["two-forms-in-a-range"]));
        assert_eq!(texts[1].rows(About::Locales), None);
        assert_eq!(texts[1].differ().len(), 1);
        // A locale that an engine has not, or that it alone has, is told by every text of it.
        for (ours, theirs) in [(own, &without[..]), (&without[..], own)] {
            let texts = case([own, own, ours], [own, own, theirs]).texts();
            assert_eq!(
                texts.iter().map(|text| (text.theirs.len(), text.differ().len())).collect::<Vec<_>>(),
                [(3, 1), (3, 1)]
            );
        }
        // What has other labels, or none, is looked at whole.
        assert_eq!(case([own; 3], [own, own, "full: a"]).texts().len(), 1);
        assert_eq!(case([own; 3], [own, own, "TypeError"]).texts().len(), 1);
    }

    /// spec 004 FR6, spec 002 FR13: what a comparison of locales finds is in its files as soon as it is found, with the row that explains it, so that a run that is stopped has left it.
    #[test]
    fn what_is_found_is_written_at_once() {
        let directory = std::env::temp_dir().join(format!("lean-web-found-{}", std::process::id()));
        std::fs::create_dir_all(&directory).unwrap();
        let mut tally = Tally { found: Some(Found::new(&directory).unwrap()), ..Tally::default() };
        let engine = Engine { name: "SpiderMonkey", profile: "spidermonkey" };
        let case = |label: &str, ours: &str, theirs: &str| Case {
            line: "range('fi', 'gregory', 0, 1)".to_string(),
            label: Some(label.to_string()),
            ours: vec![Said::Line(ours.to_string())],
            theirs: vec![(engine, Said::Line(theirs.to_string()))],
        };
        let cases = [("full", "a", "a"), ("month", "tammi–touko", "tammi–toukokuu"), ("day", "1", "2")];
        let cases = cases.map(|(label, ours, theirs)| case(label, ours, theirs)).into_iter().collect();
        tally.add_all(About::Locales, &["range('fi', 'gregory', 0, 1)".to_string()], cases).unwrap();
        // The run is not over yet.
        let read = |name: &str| std::fs::read_to_string(directory.join(name)).unwrap();
        assert_eq!(
            read(TEXTS),
            "range('fi', 'gregory', 0, 1)\tmonth\ttwo-forms-in-a-range\tSpiderMonkey\ttammi–touko\ttammi–toukokuu\n\
             range('fi', 'gregory', 0, 1)\tday\tnew\tSpiderMonkey\t1\t2\n"
        );
        assert_eq!(read("asked.txt"), "range('fi', 'gregory', 0, 1)\n");
        assert_eq!((tally.cases, tally.different.len(), tally.explained), (3, 1, 1));
        // A text of a locale that no engine has is no text that is the same, and one engine is not all of them.
        let there = |engines: usize| Case {
            theirs: vec![(engine, Said::Line("1".to_string())); engines],
            ours: vec![Said::Line("1".to_string()); engines],
            ..case("day", "1", "1")
        };
        tally.add_all(About::Locales, &[], vec![there(0), there(3)]).unwrap();
        assert_eq!((tally.cases, tally.alike, tally.by_engines), (4, 1, [1, 3, 0, 1]));
        std::fs::remove_dir_all(&directory).unwrap();
    }
}
