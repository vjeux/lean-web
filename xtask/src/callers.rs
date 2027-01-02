//! `cargo xtask callers`: which units of the texts have Lean that nothing asks for (spec 006 FR17). A definition that no program reaches does nothing, whoever has read it: nobody
//! sees that it is wrong. `lean/Callers.lean`, beside this crate's `src/`, follows what each `main` uses in the modules that are built here; this file says what a unit has in Lean,
//! by its mark or by the comments that cite its place, and joins the two.
//!
//! Three things ask: the programs of `lakefile.toml`; whoever runs a text, who calls its generated algorithms by their names; and the host of a page, whose operations these
//! call. A test asks for nothing, and neither does a theorem: one that a mark names counts when what it is about is asked for. What a theorem ties to Lean that is
//! asked for is proved to say what that does, and counts too.
//!
//! A library whose callers come with a later text says so in `spec-data/callers.txt` of its part of the project, a line for a definition or for all below a name:
//! `Web.Idl.toJs.*: a caller: html#…`. Such a line is wrong as soon as something asks for all that it names, or when that unit is written and does not. For a relation it can name the
//! requirement whose theorem is still to be proved: `Wasm.Spec.Step.*: a theorem: spec 016 FR16`.
//!
//! What nothing asks for is not written (spec 006 DEC-21): `coverage`, `progress`, `next` and `units-first` say of such a unit that nothing uses it yet (`State::Unused`), and a landing refuses
//! new ones without such a line.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::grouped;
use processors::in_parallel;
use serde::{Deserialize, Serialize};
use units::marks::{Mark, marks};

use crate::citations::{Citation, Item, citations};
use crate::cli::{Args, Verdict};
use crate::coverage::{self, AllUndone, Listed, State, THEOREM, Texts, USER};
use crate::modules::Module;
use crate::repo::{self, Repo};
use crate::specs::{self, Entry};
use crate::stock::Stock;
use crate::tree::{self, Finding, Tree};
use crate::{answers, axioms, commits, counts, deps, fetch, generate, lake, layout, modules, processes};

/// The Lean program.
const PROGRAM: &str = "Callers";

/// What calls Lean by its name and not from other Lean: who runs a text starts any of its algorithms, and these call the operations of the host of a page. By the modules below
/// these names, each group in a process of its own.
const BY_NAME: [&[&str]; 3] = [&["Ecma.Gen"], &["Intl.Gen"], &["Web.Gen", "Web.Ops", "Web.Assembly.Ops"]];

/// Where the answers of Lean are kept, by the built modules that they are about; and what each commit has, by its tree.
const KEPT: &str = "target/coverage/callers/answers";
const COUNTED: &str = "target/coverage/callers/commits";

/// The list of what is called later, in `spec-data/` of a part of the project.
pub const LATER: &str = "callers.txt";

/// The marks of AV1's text, which have a form of their own.
const OF_AV1: &str = "subprojects/codecs/crates/codecs-notation/src/marks.txt";

/// What asks for a declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Asks {
    /// A program, or an algorithm of a text.
    Asked,
    /// Nothing runs it, and a theorem says that what is asked for does what it says.
    Proved,
    /// Nobody can run it, for it is a relation, and no theorem says that what runs keeps to it.
    Unproved,
    Nothing,
}

/// A declaration that is written in a source file.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Declared {
    pub name: String,
    /// Its lines, with the comment in front of it.
    pub first: usize,
    pub last: usize,
    pub asks: Asks,
}

/// The declarations of each module, in the order of their lines, one that is inside of another behind it.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(transparent)]
pub struct Judged(BTreeMap<String, Vec<Declared>>);

impl Judged {
    /// What the modules that are built here say, slean's, which run; or what was kept of that for the same modules.
    fn of(repo: &Repo) -> Result<Judged> {
        let source = repo.path(format!("xtask/lean/{PROGRAM}.lean"));
        let source =
            std::fs::read_to_string(&source).with_context(|| format!("reading {}", source.display()))?;
        Judged::by(repo, &source)
    }

    /// The same by a program with this text, as another commit has it.
    fn by(repo: &Repo, source: &str) -> Result<Judged> {
        let build = |repo: &Repo| lake::build_libraries(repo, &[]);
        let modules = modules::of_a_whole_build(modules::after(repo, build)?);
        let built = repo.path(lake::BUILD).join(lake::MODULES);
        let stock = Stock::find(repo)?;
        let mut parts = vec![(PROGRAM.to_string(), source.to_string())];
        let hash = |module: &Module| -> Result<(String, String)> {
            let path = built.join(module.name.replace('.', "/")).with_extension("olean");
            let bytes = std::fs::read(&path).with_context(|| format!("reading {}", path.display()))?;
            Ok((module.name.clone(), fetch::sha256(&bytes)))
        };
        parts.extend(in_parallel(&modules, hash).into_iter().collect::<Result<Vec<_>>>()?);
        // Another place to start from gives other answers of the same modules.
        parts.push(("by name".to_string(), format!("{BY_NAME:?}")));
        let number = answers::number_of_parts(&parts);
        let ask = || judge(repo, &stock, &stock.compiled_from(repo, PROGRAM, source)?, &built, &modules);
        answers::kept(&repo.path(KEPT), Some(&number), counts::is_own(), ask)
    }

    fn read(lines: &str) -> Result<Judged> {
        let mut found: BTreeMap<String, Vec<Declared>> = BTreeMap::new();
        for line in lines.lines() {
            let fields: Vec<&str> = line.split('\t').collect();
            let ["declared", module, first, last, name, asks] = fields[..] else {
                bail!("{PROGRAM} printed `{line}`");
            };
            let asks = match asks {
                "asked" => Asks::Asked,
                "proved" => Asks::Proved,
                "unproved" => Asks::Unproved,
                "nothing" => Asks::Nothing,
                _ => bail!("{PROGRAM} says `{asks}` of {name}"),
            };
            let own = Declared { name: name.to_string(), first: first.parse()?, last: last.parse()?, asks };
            found.entry(module.to_string()).or_default().push(own);
        }
        for own in found.values_mut() {
            own.sort_by_key(|own| (own.first, std::cmp::Reverse(own.last), own.name.clone()));
        }
        Ok(Judged(found))
    }

    /// Every declaration by its name. Of two private ones with the same name, what is asked for says it.
    fn by_name(&self) -> BTreeMap<&str, Asks> {
        let mut found: BTreeMap<&str, Asks> = BTreeMap::new();
        for own in self.0.values().flatten() {
            let asks = found.entry(&own.name).or_insert(own.asks);
            *asks = own.asks.min(*asks);
        }
        found
    }

    /// The Lean that a comment is about: the declaration that it stands in front of or in, the innermost one, such as a constructor. One at the head of a module or
    /// between two declarations is about all that follows it as far as nobody can tell here, and something asks for that when it asks for any of the module.
    fn at(&self, module: &str, line: usize) -> Vec<&Declared> {
        let own = self.0.get(module).map_or(&[][..], Vec::as_slice);
        let inside = own.iter().filter(|own| own.first <= line && line <= own.last);
        match inside.max_by_key(|own| (own.first, std::cmp::Reverse(own.last))) {
            Some(one) => vec![one],
            None => own.iter().collect(),
        }
    }
}

/// Every declaration that a program of the project comes to, or an algorithm of a text, for who has looked at some of the programs alone (`mutate`). It builds all that there is.
pub fn asked(repo: &Repo) -> Result<BTreeSet<String>> {
    let judged = Judged::of(repo)?;
    let names = judged.by_name().into_iter().filter(|(_, asks)| *asks == Asks::Asked);
    Ok(names.map(|(name, _)| name.to_string()).collect())
}

/// Ask Lean: first what each program and each text comes to, and then what that makes of every declaration.
fn judge(repo: &Repo, stock: &Stock, program: &Path, built: &Path, modules: &[Module]) -> Result<Judged> {
    let start = |arguments: &[&str], input: &str| -> Result<String> {
        let mut command: Command = stock.command(repo, program, built);
        processes::answer(command.args(arguments), input)
            .with_context(|| format!("{PROGRAM} {}", arguments.join(" ")))
    };
    let is_below = |module: &Module, prefix: &str| {
        module.name.strip_prefix(prefix).is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
    };
    let is_run = |module: &&Module| deps::is_of_a_program(&module.name) && axioms::is_program(module);
    // Each start with the modules that it imports: a program by itself, for two of them would both declare `main`.
    let mut starts: Vec<(Vec<&str>, String)> =
        modules.iter().filter(is_run).map(|module| (vec!["reach"], format!("{}\n", module.name))).collect();
    for prefixes in BY_NAME {
        let own = modules.iter().filter(|module| prefixes.iter().any(|prefix| is_below(module, prefix)));
        let own = own.filter(|module| !deps::is_test(&module.name));
        let own: String = own.map(|module| format!("{}\n", module.name)).collect();
        if !own.is_empty() {
            starts.push(([&["reach"], prefixes].concat(), own));
        }
    }
    let mut names: BTreeSet<String> = BTreeSet::new();
    for said in in_parallel(&starts, |(arguments, input)| start(arguments, input)) {
        names.extend(said?.lines().filter_map(|line| line.strip_prefix("reached\t")).map(str::to_string));
    }
    let names = names.into_iter().collect::<Vec<_>>().join("\n");
    let of_group = |group: &Vec<&Module>| {
        let group: String = group.iter().map(|module| format!("{}\n", module.name)).collect();
        start(&["judge"], &format!("{group}\n{names}\n"))
    };
    let groups = axioms::groups(modules);
    Judged::read(&in_parallel(&groups, of_group).into_iter().collect::<Result<Vec<_>>>()?.concat())
}

/// What no build of everything has (`deps::is_apart`) is not looked at with the rest, for every landing would wait for it. There is one such program, Node: its module, the library that has the functions of Node's own C++ as
/// Lean, and the list of those that the program doesn't come to, which the generator writes from the calls that it has written. The reader of Node's source counts by that list.
const APART: [&str; 3] = ["NodeHost.Main", "NodeProgram", "lean/NodeProgram/Gen/uncalled.txt"];

/// The Lean program that finds what of that one stops with its name, for nobody has written it: `xtask/lean/Stops.lean`. And what it is asked about: V8 and the standards as one program of algorithms, what others give to the C++, and
/// what answers the operations of a host.
const STOPS: &str = "Stops";
const ASKED_OF_STOPS: [&str; 5] =
    ["NodeHost.linked", "NodeHost.outside", "NodeHost.H", "Web.Ops.operations", "Ecma.Lower.answered"];

/// What it finds, which `callers --apart --write` writes and nobody by hand: what is to be written, each with the words that it stops with, and the functions of Node's C++ that come to it, which count as open by that
/// (`crates/node-source/src/units.rs`).
const TO_WRITE: &str = "lean/NodeHost/to-write.txt";
const STOPPING: &str = "lean/NodeHost/stopping.txt";

/// Hold that list to what Lean says of the program, and the two of what stops; or write these.
fn of_apart(repo: &Repo, is_written: bool) -> Result<Vec<Finding>> {
    let [root, library, list] = APART;
    let program = root.split('.').next().unwrap_or(root);
    ensure!(lake::build_libraries(repo, &[program])? == Verdict::Pass, "{program} does not build");
    let stock = Stock::find(repo)?;
    let answer = |name: &str, args: &[&str], input: &str| -> Result<String> {
        let source = repo.path(format!("xtask/lean/{name}.lean"));
        let source =
            std::fs::read_to_string(&source).with_context(|| format!("reading {}", source.display()))?;
        let asks = stock.compiled_from(repo, name, &source)?;
        let mut command = stock.command(repo, &asks, &repo.path(lake::BUILD).join(lake::MODULES));
        processes::answer(command.args(args), input)
    };
    let said = answer(PROGRAM, &["reach"], &format!("{root}\n"))?;
    let reached: BTreeSet<String> =
        said.lines().filter_map(|line| line.strip_prefix("reached\t")).map(without_quotes).collect();
    let modules = modules::load(repo)?;
    let modules = modules.iter().filter(|module| module.library() == library);
    let placed = placed(modules.map(|module| (format!("{library}.Gen"), module.text.as_str())));
    let found = uncalled(&reached, &placed);
    let text = std::fs::read_to_string(repo.path(list)).with_context(|| format!("reading {list}"))?;
    let listed = places_listed(&text);
    println!("callers: {} functions of {library} that {root} doesn't come to", grouped(found.len()));
    let wrong = found.symmetric_difference(&listed).map(|place| {
        let why = match listed.contains(place) {
            true => "is in the list, and the program comes to it",
            false => "is not in the list, and nothing in the program comes to it",
        };
        Finding::new(list, 0, format!("`{place}` {why}: `cargo xtask gen node-program` writes it"))
    });
    let mut wrong: Vec<Finding> = wrong.collect();
    let lines: String = placed.iter().map(|(name, place)| format!("{name}\t{place}\n")).collect();
    let args: Vec<&str> = std::iter::once(root).chain(ASKED_OF_STOPS).collect();
    let stops = Stopping::read(&answer(STOPS, &args, &lines)?)?;
    println!(
        "callers: {} functions of others stop with a name; {} functions of {library} come to one, or stop themselves",
        grouped(stops.others.len()),
        grouped(stops.places().len())
    );
    for (path, text) in [(TO_WRITE, stops.to_write()), (STOPPING, stops.stopping())] {
        let here = repo.path(path);
        if is_written {
            std::fs::write(&here, &text).with_context(|| format!("writing {path}"))?;
            continue;
        }
        let there = std::fs::read_to_string(&here)
            .with_context(|| format!("reading {path}; `callers --apart --write` writes it"))?;
        for (i, (one, other)) in there
            .lines()
            .map(Some)
            .chain(std::iter::repeat(None))
            .zip(text.lines().map(Some).chain(std::iter::repeat(None)))
            .enumerate()
            .take_while(|(_, pair)| *pair != (None, None))
        {
            if one != other {
                let what = format!(
                    "Lean says `{}`, and here stands `{}`: `cargo xtask callers --apart --write` writes it",
                    other.unwrap_or("nothing"),
                    one.unwrap_or("nothing")
                );
                wrong.push(Finding::new(path, i + 1, what));
                break;
            }
        }
    }
    Ok(wrong)
}

/// What the program `Stops` says.
#[derive(Debug, Default)]
struct Stopping {
    /// How many functions each owner has.
    functions: BTreeMap<String, usize>,
    /// The functions of others that stop, `c.fork`, each with the words.
    others: BTreeMap<String, BTreeSet<String>>,
    /// What each place asks of others.
    calls: BTreeMap<String, BTreeSet<String>>,
    /// The places that stop themselves, with the words.
    own: BTreeMap<String, BTreeSet<String>>,
}

impl Stopping {
    fn read(said: &str) -> Result<Stopping> {
        let mut found = Stopping::default();
        for line in said.lines() {
            let parts: Vec<&str> = line.split('\t').collect();
            match parts[..] {
                ["function", name] => {
                    *found.functions.entry(owner_of(name).to_string()).or_default() += 1;
                }
                ["other", name, words] => {
                    found.others.entry(name.to_string()).or_default().insert(words.to_string());
                }
                ["calls", place, name] => {
                    found.calls.entry(place.to_string()).or_default().insert(name.to_string());
                }
                ["place", place, words] => {
                    found.own.entry(place.to_string()).or_default().insert(words.to_string());
                }
                _ => bail!("{STOPS} says `{line}`"),
            }
        }
        ensure!(!found.functions.is_empty() && !found.calls.is_empty(), "{STOPS} says nothing");
        Ok(found)
    }

    /// The places that come to something which stops, each with whose that is; `Node` for one that stops by itself.
    fn places(&self) -> BTreeMap<&str, BTreeSet<&str>> {
        let mut found: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
        for (place, names) in &self.calls {
            let of: BTreeSet<&str> = names
                .iter()
                .filter(|name| self.others.contains_key(*name))
                .map(|name| owner_of(name))
                .collect();
            if !of.is_empty() {
                found.insert(place, of);
            }
        }
        for place in self.own.keys() {
            found.entry(place).or_default().insert(HERE);
        }
        found
    }

    /// What is to be written: for each owner how many of its functions are there whole, and then those that are not, `c.fork<TAB>fork`, with all the words that they stop with.
    fn to_write(&self) -> String {
        let mut out = String::from(
            "# What of others stops with a name where Node's C++ comes to it, for nobody has written it (spec 021 FR25, FR26): the function, and behind a tab the words of each stop. Some do it only for some of what they can be given, and the words say for what. In front of each owner's stands how many of its functions stop nowhere. `cargo xtask callers --apart --write` writes this from what Lean's kernel has checked.\n",
        );
        for (owner, count) in &self.functions {
            let own: Vec<_> = self.others.iter().filter(|(name, _)| owner_of(name) == owner).collect();
            out.push_str(&format!("# {owner}: {} of {count}\n", count - own.len()));
            for (name, words) in own {
                let words: Vec<&str> = words.iter().map(String::as_str).collect();
                out.push_str(&format!("{name}\t{}\n", words.join("\t")));
            }
        }
        out.push_str("# In Node's C++ itself, by the place where the function begins: a form of C++ or a part of its library.\n");
        for (place, words) in &self.own {
            let words: Vec<&str> = words.iter().map(String::as_str).collect();
            out.push_str(&format!("{place}\t{}\n", words.join("\t")));
        }
        out
    }

    /// The places, a line for each: `src/env.cc:712: c openssl`.
    fn stopping(&self) -> String {
        let mut out = String::from(
            "# The functions of Node's C++ that come to something which stops with a name, by the places where they begin, each with whose that is; `node` where it stops by itself (spec 021 FR25). None of them is done. `cargo xtask callers --apart --write` writes this.\n",
        );
        for (place, owners) in self.places() {
            out.push_str(&format!("{place}: {}\n", owners.into_iter().collect::<Vec<_>>().join(" ")));
        }
        out
    }
}

/// Whose a place is that stops by itself.
const HERE: &str = "node";

/// The owner of `c.fork`.
fn owner_of(name: &str) -> &str {
    name.split('.').next().unwrap_or(name)
}

/// A name without the quotes that Lean puts around a part which is a word of its own.
fn without_quotes(name: &str) -> String {
    name.replace(['«', '»'], "")
}

/// The places of Node's source, `src/env.cc:12`, of which no function was reached. A module says in front of each what it is made from: `` /-- `node::Start`, src/node.cc:1540 -/ ``, with the line of its own behind that for a piece
/// of one.
fn uncalled(reached: &BTreeSet<String>, placed: &[(String, &str)]) -> BTreeSet<String> {
    let mut found: BTreeMap<&str, bool> = BTreeMap::new();
    for (name, place) in placed {
        *found.entry(place).or_default() |= reached.contains(&without_quotes(name));
    }
    found.into_iter().filter(|(_, is_reached)| !is_reached).map(|(place, _)| place.to_string()).collect()
}

/// The functions of these modules that have a place, each by its name in Lean.
fn placed<'t>(modules: impl Iterator<Item = (String, &'t str)>) -> Vec<(String, &'t str)> {
    let mut found = Vec::new();
    for (namespace, text) in modules {
        let mut place = None;
        for line in text.lines() {
            if let Some(what) = line.strip_prefix("/-- `").and_then(|rest| rest.strip_suffix(" -/")) {
                let own = what.rsplit_once("`, ").and_then(|(_, place)| place.split(' ').next());
                place = own.filter(|own| own.starts_with("src/") || own.starts_with("deps/"));
            } else if let Some(rest) = line.strip_prefix("def ")
                && let Some(place) = place.take()
            {
                let name = rest.split([' ', ':']).next().unwrap_or_default();
                found.push((format!("{namespace}.{name}"), place));
            }
        }
    }
    found
}

/// The places in such a list: `src/env.cc: 12 30`.
fn places_listed(text: &str) -> BTreeSet<String> {
    let lines = text.lines().filter(|line| !line.starts_with('#')).filter_map(|line| line.split_once(": "));
    lines.flat_map(|(file, own)| own.split(' ').map(move |at| format!("{file}:{at}"))).collect()
}

/// The Lean that each unit of the texts has, by the text and the unit: the names in its mark, and the comments that cite its place, `<path>:<line>`.
#[derive(Debug, Default)]
struct Has(BTreeMap<(String, String), Lean>);

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Lean {
    names: BTreeSet<String>,
    comments: BTreeSet<String>,
}

impl Has {
    /// By the files of marks of a checkout, for these units, and by the comments of its Lean: where these name a unit in a way that only the text's reader knows, `cited` has them.
    fn of(
        repo: &Repo,
        tree: &Tree,
        units: &[Listed],
        mut cited: BTreeMap<(String, String), BTreeSet<String>>,
    ) -> Result<Has> {
        let mut found = Has::default();
        for (path, text) in &tree.files {
            let inside: Vec<&str> = layout::part(path).1.split('/').collect();
            let lines = text.lines().filter(|line| !line.is_empty() && !line.starts_with(['#', ' ']));
            match inside[..] {
                _ if path == OF_AV1 => {
                    for line in lines {
                        found.add_line_of_av1(line).with_context(|| format!("{path}: `{line}`"))?;
                    }
                }

                ["spec-data", of, _, "marks.txt"] => lines.for_each(|line| found.add_mark(of, line)),
                _ => {}
            }
        }
        let said = units::Tree::read(&repo.root)?;
        for unit in units.iter().filter(|unit| is_written(unit)) {
            let mut comments = cited.remove(&(unit.text.clone(), unit.unit.clone())).unwrap_or_default();
            comments
                .extend(said.places_of(&unit.text, section_of(&unit.unit)).into_iter().map(str::to_string));
            if !comments.is_empty() {
                let own = found.0.entry((unit.text.clone(), in_one_word(&unit.unit))).or_default();
                // Whoever marks a unit says what does it, and a comment that cites the same place may be about something else there.
                if own.names.is_empty() {
                    own.comments.extend(comments);
                }
            }
        }
        found.add_wholes(units);
        Ok(found)
    }

    /// The mark of a whole clause or table, `11.3.8` or `table 29`, is for those of its sentences that are written and have nothing of their own.
    fn add_wholes(&mut self, units: &[Listed]) {
        for unit in units.iter().filter(|unit| is_written(unit)) {
            let [own, whole] = [unit.unit.as_str(), section_of(&unit.unit)]
                .map(|name| (unit.text.clone(), in_one_word(name)));
            let names = self.0.get(&whole).map(|whole| whole.names.clone()).unwrap_or_default();
            if !names.is_empty() && !self.0.contains_key(&own) {
                self.0.insert(own, Lean { names, ..Lean::default() });
            }
        }
    }

    fn add(&mut self, text: &str, unit: &str, names: impl IntoIterator<Item = String>) {
        let mut names = names.into_iter().peekable();
        if names.peek().is_some() {
            self.0.entry((text.to_string(), unit.to_string())).or_default().names.extend(names);
        }
    }

    /// A line of a file of marks: the unit, for some texts a number for its words, and the mark.
    fn add_mark(&mut self, text: &str, line: &str) {
        let Some((unit, mark)) = line.split_once(' ') else { return };
        let is_number = |word: &str| word.len() == 8 && word.bytes().all(|byte| byte.is_ascii_hexdigit());
        let mark = mark.split_once(' ').filter(|(first, _)| is_number(first)).map_or(mark, |(_, rest)| rest);
        let names = marks(mark).unwrap_or_default().into_iter().filter_map(|mark| match mark {
            Mark::Lean(names) => Some(names),
            _ => None,
        });
        self.add(text, unit, names.flatten());
    }

    /// A line of the marks of AV1: `7.11.3.2-4 1-3,note-1 lean <names>` is for units 1, 2, 3 and `note-1` of three sections.
    fn add_line_of_av1(&mut self, line: &str) -> Result<()> {
        let words: Vec<&str> = line.split_whitespace().collect();
        let [sections, places, "lean", ref names @ ..] = words[..] else { return Ok(()) };
        let several = |own: &str| -> Result<Vec<String>> {
            // What stands in front of the number that counts: `7.11.3.` and `note-`.
            let start = own.trim_end_matches(|c: char| c.is_ascii_digit() || c == '-');
            let digits = &own[start.len()..];
            let (start, digits) = match digits.strip_prefix('-') {
                Some(rest) => (format!("{start}-"), rest),
                None => (start.to_string(), digits),
            };
            let (first, last) = digits.split_once('-').unwrap_or((digits, digits));
            Ok((first.parse::<usize>()?..=last.parse()?).map(|at| format!("{start}{at}")).collect())
        };
        // An appendix is a letter, and has no number.
        let sections = if sections.contains('.') { several(sections)? } else { vec![sections.to_string()] };
        for place in places.split(',') {
            for place in several(place)? {
                for section in &sections {
                    let unit = format!("{section}/{place}");
                    self.add("av1-spec", &unit, names.iter().map(|name| name.to_string()));
                }
            }
        }
        Ok(())
    }
}

/// The section that a unit is a sentence of: `6.3/2` of `6.3`.
fn section_of(unit: &str) -> &str {
    unit.split_once('/').map_or(unit, |(section, _)| section)
}

/// The name of a unit in a file of marks, where it is one word.
fn in_one_word(unit: &str) -> String {
    unit.replace(' ', "_")
}

fn is_written(unit: &Listed) -> bool {
    matches!(unit.state, State::Done | State::ReadOnce)
}

/// A line of a list: what makes a definition, or all below a name, do something later.
#[derive(Clone, Debug)]
struct Line {
    name: String,
    by: By,
    path: String,
    line: usize,
}

/// Who asks for something later.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum By {
    /// A unit of a text, `html#…`.
    Unit(String),
    /// A requirement of a spec, whose theorem says of a relation that what runs keeps to it.
    Theorem(u16, u16),
}

impl std::fmt::Display for By {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            By::Unit(unit) => write!(f, "{unit}"),
            By::Theorem(spec, requirement) => write!(f, "spec {spec:03} FR{requirement}"),
        }
    }
}

impl By {
    fn read(what: &str) -> Option<By> {
        if let Some(unit) = what.strip_prefix(coverage::CALLER) {
            return unit.contains('#').then(|| By::Unit(unit.to_string()));
        }
        let of = what.strip_prefix(THEOREM)?.strip_prefix(": ")?;
        match citations(of)[..] {
            [Citation { spec, item: Some(Item::Requirement(requirement)), .. }] => {
                Some(By::Theorem(spec, requirement))
            }
            _ => None,
        }
    }
}

#[derive(Debug, Default)]
struct Later(Vec<Line>);

impl Later {
    /// The lists of the project, and what is no line of one.
    fn of(tree: &Tree) -> (Later, Vec<Finding>) {
        let (mut found, mut wrong) = (Later::default(), Vec::new());
        for (path, text) in
            tree.files.iter().filter(|(path, _)| layout::part(path).1 == format!("spec-data/{LATER}"))
        {
            for (i, line) in
                text.lines().enumerate().filter(|(_, line)| !line.is_empty() && !line.starts_with('#'))
            {
                match line.split_once(": ").and_then(|(name, what)| Some((name, By::read(what)?))) {
                    Some((name, by)) => found.0.push(Line { name: name.into(), by, path: path.clone(), line: i + 1 }),
                    None => wrong.push(Finding::new(
                        path,
                        i + 1,
                        "a line is `<definition>: a caller: <text>#<unit>`, or `<relation>: a theorem: spec NNN FRn`, and `<name>.*` stands for all below it",
                    )),
                }
            }
        }
        (found, wrong)
    }

    /// What asks for a definition later, by the first line that names it. A theorem is no caller: its line says nothing of a definition that waits for one.
    fn by(&self, name: &str, asks: Asks) -> Option<&By> {
        let is_said = |line: &&Line| asks == Asks::Unproved || matches!(line.by, By::Unit(_));
        self.0.iter().filter(is_said).find(|line| is_named(&line.name, name)).map(|line| &line.by)
    }

    /// The texts whose units lines name.
    fn texts(&self) -> BTreeSet<&str> {
        let units =
            self.0.iter().filter_map(|line| if let By::Unit(unit) = &line.by { Some(unit) } else { None });
        units.filter_map(|unit| Some(unit.split_once('#')?.0)).collect()
    }

    /// The lines that say nothing that is so. `is_to_come` says of a requirement whether a theorem of it is still to be proved.
    fn wrong(
        &self,
        judged: &Judged,
        units: &[Listed],
        is_to_come: &dyn Fn(u16, u16) -> bool,
    ) -> Vec<Finding> {
        let names = judged.by_name();
        let of = |Line { name, by, path, line }: &Line| {
            let own: Vec<Asks> =
                names.iter().filter(|(own, _)| is_named(name, own)).map(|(_, asks)| *asks).collect();
            let why = if own.is_empty() {
                format!("no `{name}` is written here")
            } else if own.iter().all(|asks| *asks <= Asks::Proved) {
                format!("something asks for `{name}` now: the line goes")
            } else {
                match by {
                    By::Unit(unit) => {
                        let (text, id) = unit.split_once('#')?;
                        let caller = units.iter().find(|unit| unit.text == text && unit.unit == id);
                        match caller {
                            None => format!("{text} has no unit `{id}`"),
                            Some(caller) if is_written(caller) => {
                                format!("{unit} is written and does not ask for `{name}`")
                            }
                            Some(_) => return None,
                        }
                    }
                    By::Theorem(..) if !own.contains(&Asks::Unproved) => {
                        format!("`{name}` is no relation, and waits for `{USER}` and not for a theorem")
                    }
                    By::Theorem(spec, requirement) if !is_to_come(*spec, *requirement) => {
                        format!(
                            "{by} has no theorem that is still to be proved, a `TODO theorem` in its verification plan"
                        )
                    }
                    By::Theorem(..) => return None,
                }
            };
            Some(Finding::new(path, *line, why))
        };
        self.0.iter().filter_map(of).collect()
    }
}

/// The requirements that have a theorem still to be proved, by the verification plans of the specs.
fn to_be_proved(tree: &Tree) -> BTreeSet<(u16, u16)> {
    let is_one = |entry: &Entry| matches!(entry, Entry::Todo(what) if what.starts_with("theorem "));
    let specs = specs::read(tree).0;
    let rows = specs.values().flat_map(|spec| spec.rows.iter().map(|row| (spec.number, row)));
    rows.filter(|(_, row)| row.entries.iter().chain(&row.explained).any(is_one))
        .map(|(spec, row)| (spec, row.requirement))
        .collect()
}

/// Whether a line of the list is about a definition: `Web.Idl.*` about all below `Web.Idl`.
fn is_named(own: &str, name: &str) -> bool {
    match own.strip_suffix(".*") {
        Some(above) => name.strip_prefix(above).is_some_and(|rest| rest.starts_with('.')),
        None => own == name,
    }
}

/// What the Lean of a unit lacks.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Lacks {
    /// Nothing asks for it.
    Caller,
    /// It is a relation, which nobody can run, and no theorem says that what runs keeps to it.
    Theorem,
    /// What asks for it is a unit of another text that is still to be written, `html#…`.
    Later(String),
    /// The theorem of a relation is still to be proved: `spec 016 FR16`.
    ToBeProved(String),
}

impl Lacks {
    /// Whether nobody has said what is to come.
    fn is_open(&self) -> bool {
        matches!(self, Lacks::Caller | Lacks::Theorem)
    }

    /// Whether it is a theorem, also one that somebody has said will come.
    fn is_theorem(&self) -> bool {
        matches!(self, Lacks::Theorem | Lacks::ToBeProved(_))
    }
}

impl std::fmt::Display for Lacks {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Lacks::Caller => write!(f, "{USER}"),
            Lacks::Theorem => write!(f, "{THEOREM}"),
            Lacks::Later(unit) => write!(f, "{USER}: {unit}"),
            Lacks::ToBeProved(requirement) => write!(f, "{THEOREM}: {requirement}"),
        }
    }
}

/// A unit that somebody has written, whose Lean nothing asks for.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Unasked {
    pub text: String,
    pub unit: String,
    pub subsystem: String,
    pub lacks: Lacks,
    /// The names of its mark that nothing asks for, or the comments.
    pub what: Vec<String>,
}

/// What came of the units that are written.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Found {
    /// The commit.
    pub commit: String,
    /// A number for what decides that something is asked for: two lists with other ones cannot be compared.
    #[serde(default)]
    rule: String,
    pub unasked: Vec<Unasked>,
    /// How many are written of each subsystem, and of these, how many have no Lean that anybody could ask about: generated steps, data and tables.
    written: BTreeMap<String, [usize; 2]>,
    /// The names in marks of libraries that are not built here.
    unknown: BTreeSet<String>,
}

impl Found {
    /// Those of these libraries, which are not built here, that were built where this was found: there no mark names something of them that nobody knows.
    fn not_here(&self, lacking: &BTreeSet<String>) -> Vec<String> {
        let unknown: BTreeSet<&str> = self.unknown.iter().filter_map(|name| name.split('.').next()).collect();
        lacking.iter().filter(|library| !unknown.contains(library.as_str())).cloned().collect()
    }
}

fn found(units: &[Listed], has: &Has, judged: &Judged, later: &Later) -> Found {
    let names = judged.by_name();
    let mut found = Found::default();
    for unit in units.iter().filter(|unit| is_written(unit)) {
        let of = found.written.entry(unit.subsystem.clone()).or_default();
        of[0] += 1;
        let Some(lean) = has.0.get(&(unit.text.clone(), in_one_word(&unit.unit))) else {
            of[1] += 1;
            continue;
        };
        let (known, unknown): (Vec<&String>, Vec<&String>) =
            lean.names.iter().partition(|name| names.contains_key(name.as_str()));
        found.unknown.extend(unknown.into_iter().cloned());
        // What is not asked for, with what a list says of it: every name of a mark has to be.
        let mut open: Vec<(Asks, Option<&By>)> = Vec::new();
        let mut what: Vec<String> = Vec::new();
        for name in known {
            let asks = names[name.as_str()];
            if asks > Asks::Proved {
                open.push((asks, later.by(name, asks)));
                what.push(name.clone());
            }
        }
        // Of several comments that cite a place, one whose Lean is asked for is enough: the others say more about it.
        let of_comment = |at: &String| {
            let (path, line) = at.rsplit_once(':')?;
            Some(judged.at(&Module::new(path, "").name, line.parse().ok()?))
        };
        let of_comments: Vec<&Declared> = lean.comments.iter().filter_map(of_comment).flatten().collect();
        if let Some(least) =
            of_comments.iter().map(|own| own.asks).min().filter(|least| *least > Asks::Proved)
        {
            open.push((least, of_comments.iter().find_map(|own| later.by(&own.name, own.asks))));
            what.extend(lean.comments.iter().cloned());
        }
        if open.is_empty() {
            continue;
        }
        let lacks = match open.iter().filter(|(_, by)| by.is_none()).map(|(asks, _)| asks).max() {
            Some(Asks::Unproved) => Lacks::Theorem,
            Some(_) => Lacks::Caller,
            None => {
                let by: BTreeSet<&By> = open.iter().filter_map(|(_, by)| *by).collect();
                let is_unit = |by: &&&By| matches!(by, By::Unit(_));
                let shown = |by: &mut dyn Iterator<Item = &&By>| {
                    by.map(ToString::to_string).collect::<Vec<_>>().join(", ")
                };
                match by.iter().any(|by| is_unit(&by)) {
                    true => Lacks::Later(shown(&mut by.iter().filter(is_unit))),
                    false => Lacks::ToBeProved(shown(&mut by.iter())),
                }
            }
        };
        let Listed { text, unit, subsystem, .. } = unit.clone();
        found.unasked.push(Unasked { text, unit, subsystem, lacks, what });
    }
    found
}

/// What is written and does nothing at some commit, for who shows or judges how far units are.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Unused {
    pub commit: String,
    /// As in `Found`.
    pub rule: String,
    /// The units by their texts, and by what they lack: `a caller`, `a theorem: spec 016 FR16`.
    units: BTreeMap<String, BTreeMap<String, BTreeSet<String>>>,
}

impl Unused {
    fn of(found: &Found) -> Unused {
        let mut units: BTreeMap<String, BTreeMap<String, BTreeSet<String>>> = BTreeMap::new();
        for own in &found.unasked {
            let of_text = units.entry(own.text.clone()).or_default();
            of_text.entry(own.lacks.to_string()).or_default().insert(own.unit.clone());
        }
        Unused { commit: found.commit.clone(), rule: found.rule.clone(), units }
    }

    /// What the newest commit has of those before this one of which it is known, `last`.
    pub fn at(repo: &Repo, commit: &str) -> Result<Option<Unused>> {
        Ok(last(repo, commit)?.as_ref().map(Unused::of))
    }

    /// What two commits have, by one rule for what is asked for: where the older one is known by another one, it goes by what the newer one says, and nothing has got its first use between them
    /// then.
    pub fn between(repo: &Repo, old: &str, new: &str) -> Result<[Option<Unused>; 2]> {
        let (old, new) = (Unused::at(repo, old)?, Unused::at(repo, new)?);
        let is_same = old.as_ref().map(|own| &own.rule) == new.as_ref().map(|own| &own.rule);
        Ok(if is_same { [old, new] } else { [new.clone(), new] })
    }

    /// Each unit with what it lacks.
    pub fn by_unit(&self) -> BTreeMap<(&str, &str), &str> {
        let all = self
            .units
            .iter()
            .flat_map(|(text, own)| own.iter().map(move |(lacks, units)| (text, lacks, units)));
        all.flat_map(|(text, lacks, units)| {
            units.iter().map(move |unit| ((text.as_str(), unit.as_str()), lacks.as_str()))
        })
        .collect()
    }

    /// Say it of units: of those that are written, for one that is to be written again lacks more than that.
    pub fn say_of(&self, units: &mut [Listed]) {
        let all = self.by_unit();
        for unit in units.iter_mut().filter(|unit| is_written(unit)) {
            if let Some(lacks) = all.get(&(unit.text.as_str(), unit.unit.as_str())) {
                unit.state = State::Unused { lacks: lacks.to_string(), is_read: unit.state == State::Done };
            }
        }
    }
}

/// How many of the units that a change may not bring are named for each text.
const NAMED: usize = 5;

/// What a change may not bring (spec 006 FR17): units that were not written where it starts and whose Lean nothing uses, without a line that says what will; and those that something
/// used there. `before` is what nothing used there, where that is known by the same rule. A text that is counted in another way has other units, and nobody has written these.
fn refused(
    found: &Found,
    was_written: &BTreeSet<(&str, &str)>,
    before: Option<&Unused>,
    is_recounted: &dyn Fn(&str) -> bool,
) -> Vec<Finding> {
    let before = before.map(Unused::by_unit);
    let mut all: BTreeMap<(&str, &str), Vec<&Unasked>> = BTreeMap::new();
    for own in found.unasked.iter().filter(|own| own.lacks.is_open() && !is_recounted(&own.text)) {
        let name = (own.text.as_str(), own.unit.as_str());
        let why = match (was_written.contains(&name), &before, &own.lacks) {
            (false, _, Lacks::Theorem) => {
                "are written here, and are relations that no theorem ties to what runs"
            }
            (false, ..) => "are written here, and nothing uses their Lean",
            (true, Some(before), _) if !before.contains_key(&name) => {
                "were used where this change starts, and nothing uses their Lean any more"
            }
            (true, ..) => continue,
        };
        all.entry((name.0, why)).or_default().push(own);
    }
    let say = |((text, why), units): ((&str, &str), Vec<&Unasked>)| {
        let named = units.iter().take(NAMED).map(|own| format!("{} ({})", own.unit, own.what.join(", ")));
        let more = units.len().saturating_sub(NAMED);
        let more = if more > 0 { format!(" and {} more", grouped(more)) } else { String::new() };
        let what = format!(
            "{} units {why}: {}{more}. A unit is written when a program of its library or an algorithm of a text comes to its Lean. What comes later has a line in `spec-data/{LATER}` of its part \
             of the project: `<definition>: {USER}: <text>#<unit>`, or `<relation>: {THEOREM}: spec NNN FRn`. `cargo xtask callers {text}` names all of them (spec 006 FR17)",
            grouped(units.len()),
            named.collect::<Vec<_>>().join("; ")
        );
        Finding::new(text, 0, what)
    };
    all.into_iter().map(say).collect()
}

/// A number for what decides that something is asked for: this file, and the program that it starts.
fn rule() -> String {
    let parts = [(PROGRAM, include_str!("../lean/Callers.lean")), ("callers", include_str!("callers.rs"))];
    let parts = parts.map(|(name, text)| (name.to_string(), text.to_string()));
    answers::number_of_parts(&parts).chars().take(16).collect()
}

/// `cargo xtask callers [--base <rev>] [<text>…]`: how many units of each subsystem have Lean that nothing asks for; of texts that are named, each such unit with it. It keeps what a whole
/// commit has. With a base it refuses what a change since then may not bring.
pub fn callers(repo: &Repo, args: &Args) -> Result<Verdict> {
    let named = &args.positional;
    let texts = Texts::of(repo)?;
    if let Some(name) = named.iter().find(|name| !texts.names().any(|(text, _)| text == *name)) {
        bail!("no text is called `{name}`");
    }
    let tree = Tree::load(repo)?;
    let (later, mut wrong) = Later::of(&tree);
    // The units that lines of the lists name are asked for too, so that they can be held to them.
    let of_callers = later.texts();
    let is_named = |text: &str| named.is_empty() || named.iter().any(|name| name == text);
    let mut units =
        coverage::listed_here(repo, &texts, &|text, _| is_named(text) || of_callers.contains(text))?.units;
    let judged = Judged::of(repo)?;
    let to_be_proved = to_be_proved(&tree);
    wrong.extend(
        later.wrong(&judged, &units, &|spec, requirement| to_be_proved.contains(&(spec, requirement))),
    );
    units.retain(|unit| is_named(&unit.text));
    let cited = texts.cited(repo, &units.iter().map(|unit| unit.text.as_str()).collect())?;
    let has = Has::of(repo, &tree, &units, cited)?;
    let commit = repo::output(repo.command("git").args(["rev-parse", "HEAD"]))?.trim().to_string();
    let found = Found { commit, rule: rule(), ..found(&units, &has, &judged, &later) };
    ensure!(!found.written.is_empty(), "nothing of it is written");
    if let Some(other) = args.value("rule-of") {
        let source = format!("{other}:xtask/lean/{PROGRAM}.lean");
        let source = repo::output(repo.command("git").args(["show", &source]))?;
        let before = self::found(&units, &has, &Judged::by(repo, &source)?, &later);
        print!("{}", changed(&before, &found, other, !named.is_empty()));
        return Ok(Verdict::Pass);
    }
    // What a commit has is known also when a change may not bring it.
    if named.is_empty() && wrong.is_empty() && repo.is_clean()? {
        answers::keep(&repo.path(COUNTED), &repo.tree_of("HEAD")?, &serde_json::to_string(&found)?)?;
    }
    if let Some(base) = args.value("base") {
        wrong.extend(refused_since(repo, base, &found)?);
    }
    if args.flag("apart") {
        wrong.extend(of_apart(repo, args.flag("write"))?);
    } else {
        ensure!(!args.flag("write"), "`--write` goes with `--apart`");
    }
    let verdict = tree::report("callers", &mut wrong);
    print!("{}", show(&found, !named.is_empty()));
    for name in named {
        print!("{}", without_lean(name, &units, &has));
    }
    Ok(verdict)
}

/// What another rule makes of the same units: how many of each subsystem lack a caller or a theorem by it that they had by the one before, and how many no longer.
fn changed(before: &Found, now: &Found, other: &str, is_each: bool) -> String {
    let by = |found: &Found| -> BTreeMap<(String, String, String), Lacks> {
        let own = found.unasked.iter();
        own.map(|own| ((own.subsystem.clone(), own.text.clone(), own.unit.clone()), own.lacks.clone()))
            .collect()
    };
    let (before, now) = (by(before), by(now));
    let lost = now.iter().filter(|(name, _)| !before.contains_key(*name));
    let lost = lost
        .map(|(name, lacks)| (name, usize::from(lacks.is_theorem()), format!("lacks {lacks}, and did not")));
    let gained = before.iter().filter(|(name, _)| !now.contains_key(*name));
    let gained = gained.map(|(name, lacks)| (name, 2, format!("lacked {lacks}, and does not")));
    let mut of: BTreeMap<&str, [usize; 3]> = BTreeMap::new();
    let mut each = String::new();
    for ((subsystem, text, unit), column, says) in lost.chain(gained) {
        of.entry(subsystem).or_default()[column] += 1;
        each += &format!("{text}:{unit}\t{says}\n");
    }
    let mut out = if is_each { each + "\n" } else { String::new() };
    out += &format!(
        "By the rule here and not by that of {other}, of the units that are written:\n\n| Subsystem | Nothing asks for its Lean | No theorem ties it to what runs | Has what it lacked |\n|---|---|---|---|\n"
    );
    let row = |name: &str, own: &[usize; 3]| format!("| {name} | {} |\n", own.map(grouped).join(" | "));
    of.iter().for_each(|(name, own)| out += &row(name, own));
    let sum = of.values().fold([0; 3], |sum, own| std::array::from_fn(|i| sum[i] + own[i]));
    out + &row("**All**", &sum)
}

/// Of a text that is asked for by its name, the written units that nobody can ask about: neither a mark names Lean for them nor does a comment. For generated steps, data and tables that is right; for other ones it hides whether something uses them, as it did for all of
/// ISO 32000-2, whose reader alone knew what the comments name (Dec 31 2026).
fn without_lean(text: &str, units: &[Listed], has: &Has) -> String {
    let is_known = |unit: &&Listed| has.0.contains_key(&(unit.text.clone(), in_one_word(&unit.unit)));
    let own = units.iter().filter(|unit| unit.text == text && is_written(unit));
    let without: Vec<&str> = own.filter(|unit| !is_known(unit)).map(|unit| unit.unit.as_str()).collect();
    if without.is_empty() {
        return String::new();
    }
    let more = if without.len() > NAMED { ", …" } else { "" };
    format!(
        "\n{text}: {} units have neither a mark that names Lean nor a comment, which is right only for what is generated or data: {}{more}\n",
        grouped(without.len()),
        without.iter().take(NAMED).copied().collect::<Vec<_>>().join(", ")
    )
}

/// What the commits since a base may not bring.
fn refused_since(repo: &Repo, base: &str, found: &Found) -> Result<Vec<Finding>> {
    let Some(listing) = coverage::listed_at(repo, base)? else {
        println!("without the counts of {base}: its own program does not say yet how far each unit is");
        return Ok(Vec::new());
    };
    let was_written = listing.units.iter().filter(|unit| is_written(unit));
    let was_written: BTreeSet<(&str, &str)> =
        was_written.map(|unit| (unit.text.as_str(), unit.unit.as_str())).collect();
    let before = known(repo, &repo.tree_of(base)?)?.filter(|before| before.rule == found.rule);
    if before.is_none() {
        println!(
            "without what nothing used at {base}: nobody has found that by the same rule, so what has lost its caller since is not looked for"
        );
    }
    let lacking = generate::lacking(repo)?.libraries;
    let gone = before.as_ref().map(|before| before.not_here(&lacking)).unwrap_or_default();
    if !gone.is_empty() {
        println!(
            "without a look for what has lost its caller since {base}: {} was built there and is not here, and can be what uses it",
            gone.join(", ")
        );
    }
    let before = before.filter(|_| gone.is_empty()).as_ref().map(Unused::of);
    let messages: Vec<String> =
        commits::since(repo, base)?.into_iter().map(|commit| commit.message).collect();
    let recounted: Vec<String> =
        messages.iter().flat_map(|message| commits::labelled(message, "Recounted:")).collect();
    let is_recounted = |text: &str| {
        recounted.iter().filter_map(|line| line.split_once(':')).any(|(own, _)| own == text || own == "*")
    };
    let takes_out = AllUndone::of(messages.iter().map(String::as_str)).takes_out();
    let (left, said) = with_what_goes_out(found, &was_written, before.as_ref(), &is_recounted, takes_out);
    for lost in said {
        println!("said, and not refused, for a commit takes Lean out (`Undone:`): {lost}");
    }
    Ok(left)
}

/// What is refused, and what is only said, where Lean goes out that no sentence had asked for (spec 006 DEC-27): that can have been all that used something else, which counts from then on as what nothing uses. Nobody keeps what is wrong for it, and nobody has to write something new in
/// its place first.
fn with_what_goes_out(
    found: &Found,
    was_written: &BTreeSet<(&str, &str)>,
    before: Option<&Unused>,
    is_recounted: &dyn Fn(&str) -> bool,
    takes_out: bool,
) -> (Vec<Finding>, Vec<Finding>) {
    let all = refused(found, was_written, before, is_recounted);
    if !takes_out {
        return (all, Vec::new());
    }
    let left = refused(found, was_written, None, is_recounted);
    let said = all.into_iter().filter(|own| !left.contains(own)).collect();
    (left, said)
}

/// Where what a commit has is kept, by its tree.
fn place(repo: &Repo, tree: &str) -> PathBuf {
    repo.path(COUNTED).join(tree)
}

/// The file with that for everybody else, where it was found and every library is built: one whose text is not here uses nothing, and what it alone uses would seem to be of no use.
pub fn for_others(repo: &Repo, tree: &str) -> Result<Option<PathBuf>> {
    let place = place(repo, tree);
    Ok((place.is_file() && generate::lacking(repo)?.libraries.is_empty()).then_some(place))
}

/// What a commit has, by its tree, when somebody has found that, here or on a machine that lands: which Lean is asked for is known only when all of it is built. A machine that lands goes by its
/// own; on any other one what was found here comes last, for a library whose text is not here uses nothing.
fn known(repo: &Repo, tree: &str) -> Result<Option<Found>> {
    let own = || std::fs::read_to_string(place(repo, tree)).ok();
    let shared = || -> Result<Option<String>> {
        let blob = counts::with_callers(repo)?.remove(tree);
        blob.map(|blob| repo::output(repo.command("git").args(["cat-file", "blob", &blob]))).transpose()
    };
    let text = match counts::is_own().then(own).flatten() {
        Some(text) => Some(text),
        None => shared()?.or_else(own),
    };
    let read =
        |text: String| serde_json::from_str(&text).with_context(|| format!("reading the callers of {tree}"));
    text.map(read).transpose()
}

/// The newest commit from this one back of which that is known.
pub fn last(repo: &Repo, commit: &str) -> Result<Option<Found>> {
    let trees = repo::output(repo.command("git").args(["log", "-200", "--format=%T", commit]))?;
    let shared = counts::with_callers(repo)?;
    let tree = trees.lines().find(|tree| place(repo, tree).is_file() || shared.contains_key(*tree));
    tree.map_or(Ok(None), |tree| known(repo, tree))
}

impl Unused {
    /// What `next` says of units that do nothing, each with the command that names them.
    pub fn in_words(&self, units: &[&Listed]) -> String {
        let mut out = String::new();
        for (is_of_a_relation, what) in [
            (false, "nothing uses their Lean yet"),
            (true, "no theorem says that what runs does what their Lean says"),
        ] {
            let is_one = |unit: &&&Listed| matches!(&unit.state, State::Unused { lacks, .. } if lacks.starts_with(THEOREM) == is_of_a_relation);
            let texts: Vec<&str> = units.iter().filter(is_one).map(|unit| unit.text.as_str()).collect();
            if !texts.is_empty() {
                let names: BTreeSet<&str> = texts.iter().copied().collect();
                let names = names.into_iter().collect::<Vec<_>>().join(" ");
                let count = grouped(texts.len());
                out += &format!(
                    "{count} are written, and {what} (spec 006 FR17, at {}): `cargo xtask callers {names}` names them.\n",
                    self.commit()
                );
            }
        }
        out
    }

    /// The first digits of the commit.
    pub fn commit(&self) -> &str {
        &self.commit[..self.commit.len().min(9)]
    }
}

fn show(found: &Found, is_each: bool) -> String {
    let mut out = String::new();
    if is_each {
        for Unasked { text, unit, lacks, what, .. } in &found.unasked {
            out += &format!("{text}:{unit}\t{lacks}\t{}\n", what.join(", "));
        }
        out += "\n";
    }
    out += "| Subsystem | Written | Nothing asks for its Lean | No theorem ties it to what runs | Called by a later text | Generated, or data |\n|---|---|---|---|---|---|\n";
    let mut open: BTreeMap<&str, [usize; 3]> = BTreeMap::new();
    for unit in &found.unasked {
        let kind = match unit.lacks {
            Lacks::Caller => 0,
            Lacks::Theorem | Lacks::ToBeProved(_) => 1,
            Lacks::Later(_) => 2,
        };
        open.entry(&unit.subsystem).or_default()[kind] += 1;
    }
    let row = |name: &str, [written, without]: [usize; 2], [caller, theorem, later]: [usize; 3]| {
        let cells = [written, caller, theorem, later, without].map(grouped).join(" | ");
        format!("| {name} | {cells} |\n")
    };
    for (subsystem, numbers) in &found.written {
        out += &row(subsystem, *numbers, open.get(subsystem.as_str()).copied().unwrap_or_default());
    }
    let sum = found.written.values().fold([0; 2], |sum, own| [sum[0] + own[0], sum[1] + own[1]]);
    let of_all = open.values().fold([0; 3], |sum, own| [sum[0] + own[0], sum[1] + own[1], sum[2] + own[2]]);
    out += &row("**All**", sum, of_all);
    if !found.unknown.is_empty() {
        let shown: Vec<&str> = found.unknown.iter().take(3).map(String::as_str).collect();
        let count = grouped(found.unknown.len());
        out += &format!(
            "\n{count} names in marks are of libraries that are not built here, such as {}\n",
            shown.join(", ")
        );
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::repo;

    fn unit(place: &str, state: State) -> Listed {
        let (text, unit) = place.split_once(':').unwrap();
        Listed { text: text.into(), unit: unit.into(), subsystem: "Shapes".into(), state }
    }

    /// spec 006 FR17, spec 003 FR17: of a program that no build of everything has, a place counts as called when one of its functions is: a template has one for each thing that it is filled in with, and a long function has
    /// pieces. What the generator made itself has no place.
    #[test]
    fn what_a_program_apart_does_not_come_to_is_named_by_its_place() {
        let text = "/-- `a::f`, src/a.cc:3 -/\ndef a.f (x : Ptr) : M Unit := do\n\n/-- `a::f`, src/a.cc:3 :9 -/\ndef a.f.loop_9 : M Unit := do\n\n\
                    /-- `a::g<int>`, src/a.h:7 -/\ndef a.g : M Unit := do\n\n/-- `a::g<char>`, src/a.h:7 -/\ndef a.g_2 : M Unit := do\n\n\
                    /-- `a::end`, src/a.cc:12 -/\ndef a.«end» : M Unit := do\n\n/-- `a::h`, src/a.cc:20 -/\ndef a.h (x : Ptr) : M Unit := do\n\n\
                    /-- a call through a pointer, made here -/\ndef called.p : M Unit := do\n\n/-- `std::x`, __memory/a.h:4 -/\ndef std.x : M Unit := do\n";
        let reached =
            |names: &[&str]| names.iter().map(|name| format!("P.Gen.{name}")).collect::<BTreeSet<_>>();
        let of =
            |names: &[&str]| uncalled(&reached(names), &placed(std::iter::once(("P.Gen".to_string(), text))));
        let places = |all: &[&str]| all.iter().map(ToString::to_string).collect::<BTreeSet<_>>();
        assert_eq!(of(&["a.f", "a.g_2", "a.end", "a.h"]), places(&[]));
        assert_eq!(of(&["a.f.loop_9", "a.g"]), places(&["src/a.cc:12", "src/a.cc:20"]));
        assert_eq!(of(&[]), places(&["src/a.cc:3", "src/a.cc:12", "src/a.cc:20", "src/a.h:7"]));
        // The list has the same places, a line for each file.
        assert_eq!(
            places_listed("# head: 1\nsrc/a.cc: 12 20\nsrc/a.h: 7\n"),
            places(&["src/a.cc:12", "src/a.cc:20", "src/a.h:7"])
        );
    }

    /// A small program of the form that Node's has: two owners of functions, a list for any type of elements, two functions with a place, and the algorithms that the host's side calls.
    const SMALL: &str = r#"
namespace Ecma.Notation
inductive Lit | algorithm (n : Nat) | num (n : Nat)
inductive Expr | call (f : Nat) (args : List Expr) | lit (v : Lit) | method (o : Expr) (m : Nat) (args : List Expr)
inductive Body | steps (e : Expr) | hostDefined | untranscribed
structure Alg where
  id : Nat
  body : Body
structure Schema where
  id : Nat
  methods : List (Nat × Nat)
end Ecma.Notation
namespace Ecma
abbrev AlgId := Nat
end Ecma
namespace Node.Cpp
abbrev M (α : Type) := Except String α
def missing {α : Type} (what : String) : M α := .error what
def broken {α : Type} (what : String) : M α := .error what
end Node.Cpp
open Node.Cpp Ecma.Notation
structure OutsideC where
  fork : Nat → M Nat
  read : Nat → M Nat
  kill : Nat → M Nat
structure OutsideV8 where
  get : Nat → M Nat
  set : Nat → M Nat
  on : Nat → M Nat
  hash : Nat → M Nat
structure Outside where
  c : OutsideC
  v8 : OutsideV8
namespace NodeHost
def call (alg : Ecma.AlgId) (_args : List Nat) : M Nat := .ok alg
def callback (alg : Ecma.AlgId) (_p : Nat) : Nat := alg
end NodeHost
def steps : Alg := ⟨300, .steps (.call 301 [.lit (.num 1)])⟩
def other : Alg := ⟨301, .steps (.method (.lit (.num 0)) 400 [])⟩
def open_ : Alg := ⟨302, .untranscribed⟩
def comesToOpen : Alg := ⟨303, .steps (.lit (.algorithm 302))⟩
def ofHost : Alg := ⟨304, .hostDefined⟩
def answered : Alg := ⟨305, .hostDefined⟩
def asksHost : Alg := ⟨306, .steps (.call 304 [.call 305 []])⟩
def linked : List Alg × List Schema := ([steps, other, open_, comesToOpen, ofHost, answered, asksHost], [⟨500, [(400, 300)]⟩])
def host : List Nat := [305]
/-- Only for zero. -/
def killed (n : Nat) : M Nat := if n == 0 then .ok 1 else missing s!"kill of {n}"
def given : OutsideC where
  fork _ := missing "fork"
  read n := .ok n
  kill := killed
def v8 : OutsideV8 where
  get n := NodeHost.call 300 [n]
  set n := NodeHost.call 303 [n]
  on n :=
    let f (kind : Ecma.AlgId) (k : Nat) := NodeHost.callback kind k
    .ok (f 306 n + f 300 n)
  hash n := if n == 7 then broken "never" else .ok n
def outside : Outside := { c := given, v8 }
structure Element where
  isPlain : Bool
  make : Nat → M Unit
namespace List_
def grow (T : Element) (n : Nat) : M Unit := do
  if T.isPlain then return ()
  T.make n
def size (_T : Element) (n : Nat) : M Nat := .ok n
end List_
namespace P
def atOnce (o : Outside) (n : Nat) : M Nat := do return (← o.c.read n) + (← o.v8.get n)
def forks (o : Outside) (n : Nat) : M Nat := do
  let m ← o.v8.set n
  if m == 3 then o.c.fork m else atOnce o m
def plain (n : Nat) : M Unit := List_.grow ⟨true, fun _ => missing "a plain one"⟩ n
def whole (n : Nat) : M Unit := do
  let _ ← List_.size ⟨false, fun _ => missing "never made"⟩ n
  List_.grow ⟨false, fun _ => missing "a whole one"⟩ n
end P
"#;

    /// spec 006 FR17, spec 004 FR25, spec 021 FR25, FR26: what stops with its name is found in the definitions that the kernel has checked, and who comes to it: through a function by hand that stops only for some of what it is given, through an algorithm
    /// that has no steps or that the host doesn't answer, and through what a template does with its elements. A function with a place is looked at by itself, and a stop that can't be is none.
    #[test]
    fn what_stops_is_found_in_the_checked_terms() {
        let repo = Repo::find().unwrap();
        let directory = std::env::temp_dir().join(format!("lean-web-stops-{}", std::process::id()));
        std::fs::create_dir_all(&directory).unwrap();
        let stock = Stock::find(&repo).unwrap();
        let file = directory.join("Small.lean");
        std::fs::write(&file, SMALL).unwrap();
        let mut compile = stock.command(&repo, &stock.program("lean"), &directory);
        compile.arg("--root").arg(&directory).arg("-o").arg(file.with_extension("olean")).arg(&file);
        repo::output(&mut compile).unwrap();
        let mut program = stock.command(&repo, &stock.compiled(&repo, STOPS).unwrap(), &directory);
        let places = "P.atOnce\ta.cc:1\nP.forks\ta.cc:5\nP.plain\ta.cc:9\nP.whole\ta.h:2\n";
        let said = processes::answer(program.args(["Small", "linked", "outside", "host"]), places).unwrap();
        std::fs::remove_dir_all(&directory).unwrap();
        let found = Stopping::read(&said).unwrap();
        let list = found.to_write();
        let lines: Vec<&str> = list.lines().skip(1).collect();
        assert_eq!(
            lines,
            [
                "# c: 1 of 3",
                "c.fork\tfork",
                "c.kill\tkill of ",
                "# v8: 2 of 4",
                "v8.on\tnobody answers `\u{1}0`",
                "v8.set\t`\u{1}.` has no steps",
                "# In Node's C++ itself, by the place where the function begins: a form of C++ or a part of its library.",
                "a.h:2\ta whole one",
            ]
        );
        // The one that asks only for what is there, and the one whose elements are plain, are none of them.
        assert_eq!(found.stopping().lines().skip(1).collect::<Vec<_>>(), ["a.cc:5: c v8", "a.h:2: node"]);
        assert!(Stopping::read("function\tc.fork\n").is_err() && Stopping::read("what\n").is_err());
    }

    /// spec 006 FR17: a unit whose mark names Lean that nothing asks for is open, and so is one that only a comment accounts for, where that stands at such Lean. What has no
    /// Lean of its own, and what nobody has written, is none of them. What a later text calls is told apart, and so is a relation that no theorem ties to what runs.
    #[test]
    fn lean_that_nothing_asks_for_is_open() {
        let judged = Judged::read(
            "declared\tA.One\t3\t5\tA.used\tasked\n\
             declared\tA.One\t7\t9\tA.dead\tnothing\n\
             declared\tA.One\t8\t8\tA.dead.inner\tasked\n\
             declared\tA.One\t11\t12\tA.said\tproved\n\
             declared\tA.One\t14\t15\tA.Rule\tunproved\n\
             declared\tA.Two\t2\t4\tA.alone\tnothing\n\
             declared\tA.Two\t6\t7\tA.word\tnothing\n\
             declared\tA.Three\t6\t7\tA.word\tasked",
        )
        .unwrap();
        let mut has = Has::default();
        for (text, line) in [
            ("one", "1 A.used"),
            ("one", "2 A.used, A.dead; choice"),
            ("one", "3 6133b6cd A.dead"),
            ("one", "4 A.said"),
            ("one", "5 A.word"),
            ("one", "6 reader"),
            ("one", "7 Gone.name"),
            ("one", "10 A.used, A.Rule"),
            ("one", "11 A.Rule, A.dead"),
            ("one", "12 A.alone"),
            ("one", "13 A.alone, A.dead"),
            ("one", "a_table A.dead"),
        ] {
            has.add_mark(text, line);
        }
        let mut comments = |unit: &str, places: &[&str]| {
            let own = has.0.entry(("two".into(), unit.into())).or_default();
            own.comments = places.iter().map(|place| place.to_string()).collect();
        };
        comments("1", &["lean/A/One.lean:3"]);
        comments("2", &["lean/A/One.lean:7"]);
        comments("3", &["lean/A/One.lean:8"]);
        comments("4", &["lean/A/One.lean:7", "lean/A/One.lean:11"]);
        // At the head of a module it is about all that is there.
        comments("5", &["lean/A/One.lean:1"]);
        comments("6", &["lean/A/Two.lean:1"]);
        comments("7", &["lean/A/Gen/Made.lean:1"]);
        let of_one = ["1", "2", "3", "4", "5", "6", "7", "a table", "8", "10", "11", "12", "13"];
        let of_two = ["1", "2", "3", "4", "5", "6", "7"];
        let written = of_one
            .iter()
            .map(|own| format!("one:{own}"))
            .chain(of_two.iter().map(|own| format!("two:{own}")));
        let mut units: Vec<Listed> = written.map(|place| unit(&place, State::ReadOnce)).collect();
        units.push(unit("one:9", State::ToWrite(["a table".to_string()].into())));
        let tree = Tree {
            files: BTreeMap::from([
                (
                    "spec-data/callers.txt".to_string(),
                    "# Later.\n\nA.alone: a caller: one#9\nA.gone.*: a caller: one#9\nA.Rule: a theorem: spec 016 FR16\n"
                        .to_string(),
                ),
                (
                    "subprojects/a/spec-data/callers.txt".to_string(),
                    "A.used: a caller: one#9\nA.dead: a caller: one#1\nA.alone: one#9\nA.dead: a theorem: spec 016 FR16\n\
                     A.Rule: a theorem: spec 016 FR1\nA.Rule: a theorem: spec 016\n"
                        .to_string(),
                ),
            ]),
            ..Tree::default()
        };
        let (later, wrong) = Later::of(&tree);
        let is_to_come = |spec: u16, requirement: u16| (spec, requirement) == (16, 16);
        let wrong = wrong.into_iter().chain(later.wrong(&judged, &units, &is_to_come));
        let wrong: Vec<String> = wrong.map(|own| own.to_string()).collect();
        let expected = [
            "subprojects/a/spec-data/callers.txt:3: a line is ",
            "subprojects/a/spec-data/callers.txt:6: a line is ",
            "spec-data/callers.txt:4: no `A.gone.*` is written here",
            "subprojects/a/spec-data/callers.txt:1: something asks for `A.used` now",
            "subprojects/a/spec-data/callers.txt:2: one#1 is written and does not ask for `A.dead`",
            "subprojects/a/spec-data/callers.txt:4: `A.dead` is no relation, and waits for `a caller` and not for a theorem",
            "subprojects/a/spec-data/callers.txt:5: spec 016 FR1 has no theorem that is still to be proved",
        ];
        assert_eq!(wrong.len(), expected.len(), "{wrong:#?}");
        assert!(
            expected.iter().zip(&wrong).all(|(expected, wrong)| wrong.starts_with(expected)),
            "{wrong:#?}"
        );
        assert_eq!(later.texts(), ["one"].into());
        let later = Later(vec![later.0[0].clone()]);
        let found = found(&units, &has, &judged, &later);
        let open = found
            .unasked
            .iter()
            .map(|own| (format!("{}:{}", own.text, own.unit), own.lacks.clone(), own.what.join(" ")));
        let expected = [
            ("one:2", Lacks::Caller, "A.dead"),
            ("one:3", Lacks::Caller, "A.dead"),
            ("one:a table", Lacks::Caller, "A.dead"),
            ("one:10", Lacks::Theorem, "A.Rule"),
            ("one:11", Lacks::Caller, "A.Rule A.dead"),
            ("one:12", Lacks::Later("one#9".into()), "A.alone"),
            ("one:13", Lacks::Caller, "A.alone A.dead"),
            ("two:2", Lacks::Caller, "lean/A/One.lean:7"),
            // Of what follows the head of a module, one is enough here too.
            ("two:6", Lacks::Later("one#9".into()), "lean/A/Two.lean:1"),
        ];
        let expected = expected.map(|(unit, lacks, what)| (unit.to_string(), lacks, what.to_string()));
        assert_eq!(open.collect::<Vec<_>>(), expected);
        // A line for all below a name says which theorem ties the relations there, and leaves open what waits for a caller.
        let of_all = Line {
            name: "A.*".into(),
            by: By::Theorem(16, 16),
            path: "spec-data/callers.txt".into(),
            line: 1,
        };
        let with_all = super::found(&units, &has, &judged, &Later(vec![of_all]));
        let lacks = |unit: &str| with_all.unasked.iter().find(|own| own.unit == unit).unwrap().lacks.clone();
        assert_eq!(lacks("10"), Lacks::ToBeProved("spec 016 FR16".into()));
        assert_eq!([lacks("3"), lacks("11"), lacks("12")], [Lacks::Caller, Lacks::Caller, Lacks::Caller]);
        assert_eq!(found.written["Shapes"], [20, 2]);
        assert_eq!(found.unknown, ["Gone.name".to_string()].into());
        let shown = show(&found, true);
        assert!(shown.starts_with("one:2\ta caller\tA.dead\n"), "{shown}");
        assert!(shown.contains("one:12\ta caller: one#9\tA.alone\n"), "{shown}");
        assert!(shown.contains("| **All** | 20 | 6 | 1 | 2 | 2 |"), "{shown}");
        assert!(Judged::read("declared\tA\t1\t2\tA.b\tperhaps").is_err());
        let kept: Found = serde_json::from_str(&serde_json::to_string(&found).unwrap()).unwrap();
        assert_eq!(kept, found);
    }

    /// spec 006 FR17: whoever changes what counts as asked for sees what that makes of the units that are there: how many of each part lose what they had, and which.
    #[test]
    fn another_rule_says_what_it_changes() {
        let of = |unasked: &[(&str, Lacks)]| Found {
            unasked: unasked.iter().map(|(place, lacks)| self::unasked(place, lacks.clone())).collect(),
            ..Found::default()
        };
        let before = of(&[("one:1", Lacks::Caller), ("one:2", Lacks::Theorem)]);
        let now = of(&[
            ("one:2", Lacks::Theorem),
            ("one:3", Lacks::Theorem),
            ("two:1", Lacks::Caller),
            // One whose theorem somebody has said will come has lost it as well.
            ("two:2", Lacks::ToBeProved("spec 016 FR2".into())),
        ]);
        let shown = changed(&before, &now, "0123", true);
        let each = "one:3\tlacks a theorem, and did not\ntwo:1\tlacks a caller, and did not\ntwo:2\tlacks a theorem: spec 016 FR2, and did not\none:1\tlacked a caller, and does not\n\n";
        assert!(shown.starts_with(each), "{shown}");
        assert!(shown.contains("| Shapes | 1 | 2 | 1 |\n| **All** | 1 | 2 | 1 |\n"), "{shown}");
        assert!(changed(&now, &now, "0123", false).ends_with("|---|---|---|---|\n| **All** | 0 | 0 | 0 |\n"));
    }

    fn unasked(place: &str, lacks: Lacks) -> Unasked {
        let Listed { text, unit, subsystem, .. } = unit(place, State::Done);
        Unasked { text, unit, subsystem, lacks, what: vec!["A.dead".to_string()] }
    }

    /// spec 006 FR17: a unit that only its text's reader finds in a comment, `0x89eb6e57`, goes by the Lean at that comment, as one does whose comment has its section; and where it has a mark, by what this names.
    #[test]
    fn comments_that_a_reader_finds_count() {
        let root = std::env::temp_dir().join(format!("lean-web-cited-{}", std::process::id()));
        std::fs::create_dir_all(root.join("lean/A")).unwrap();
        std::fs::write(root.join("lean/A/One.lean"), "/-- (0x89eb6e57) -/\ndef dead := 1\n").unwrap();
        let tree = Tree {
            files: BTreeMap::from([(
                "subprojects/a/spec-data/pdf/2/marks.txt".to_string(),
                "2 A.used\n".to_string(),
            )]),
            ..Tree::default()
        };
        let units: Vec<Listed> = ["pdf:1", "pdf:2", "pdf:3"].map(|place| unit(place, State::ReadOnce)).into();
        let by = |unit: &str| {
            (("pdf".to_string(), unit.to_string()), BTreeSet::from(["lean/A/One.lean:1".to_string()]))
        };
        let has = Has::of(
            &Repo { root: root.clone() },
            &tree,
            &units,
            BTreeMap::from([by("1"), by("2"), by("gone")]),
        )
        .unwrap();
        std::fs::remove_dir_all(&root).unwrap();
        let judged =
            Judged::read("declared\tA.One\t1\t2\tdead\tnothing\ndeclared\tA.One\t4\t5\tA.used\tasked")
                .unwrap();
        let found = found(&units, &has, &judged, &Later::default());
        let open: Vec<(&str, &Lacks, String)> =
            found.unasked.iter().map(|own| (own.unit.as_str(), &own.lacks, own.what.join(" "))).collect();
        assert_eq!(open, [("1", &Lacks::Caller, "lean/A/One.lean:1".to_string())]);
        // The third has no Lean that anybody could ask about, and that is said.
        assert_eq!(found.written["Shapes"], [3, 1]);
        let said = without_lean("pdf", &units, &has);
        assert!(said.starts_with("\npdf: 1 units have neither") && said.ends_with(": 3\n"), "{said}");
        assert_eq!(without_lean("pdf", &units[..2], &has), "");
    }

    /// spec 006 FR17: the mark of a whole clause counts for each of its sentences that has nothing of its own, and not for one that has a mark or is still open.
    #[test]
    fn the_mark_of_a_clause_is_for_its_sentences() {
        let units = [
            unit("pdf:7.1/1", State::ReadOnce),
            unit("pdf:7.1/2", State::ReadOnce),
            unit("pdf:7.1/3", State::ToWrite(["a table".to_string()].into())),
            unit("pdf:7.2/1", State::Done),
        ];
        let mut has = Has::default();
        ["7.1 A.dead, A.used", "7.1/2 A.used", "7.2 reader"]
            .iter()
            .for_each(|line| has.add_mark("pdf", line));
        has.add_wholes(&units);
        let of = |unit: &str| {
            let own = has.0.get(&("pdf".to_string(), unit.to_string()));
            own.map(|own| own.names.iter().map(String::as_str).collect::<Vec<_>>())
        };
        assert_eq!(of("7.1/1").unwrap(), ["A.dead", "A.used"]);
        assert_eq!(of("7.1/2").unwrap(), ["A.used"]);
        assert_eq!([of("7.1/3"), of("7.2/1")], [None, None]);
    }

    /// spec 006 FR17: what nothing uses is no written unit, for whoever shows or judges how far units are; whether somebody has read it is kept, and one that lacks more than that is said to.
    #[test]
    fn what_nothing_uses_is_not_written() {
        let of_requirement = || Lacks::ToBeProved("spec 016 FR16".into());
        let found = Found {
            commit: "0123456789abcdef".into(),
            unasked: vec![
                unasked("one:1", Lacks::Caller),
                unasked("one:2", Lacks::Theorem),
                unasked("one:3", Lacks::Later("html#a".into())),
                unasked("two:1", of_requirement()),
                unasked("two:2", Lacks::Caller),
            ],
            ..Found::default()
        };
        let unused = Unused::of(&found);
        let open = State::ToWrite(["a table".to_string()].into());
        let mut units = vec![
            unit("one:1", State::Done),
            unit("one:2", State::ReadOnce),
            unit("one:3", State::ReadOnce),
            unit("one:4", State::Done),
            unit("two:1", State::Done),
            unit("two:2", open.clone()),
        ];
        unused.say_of(&mut units);
        let is = |lacks: &str, is_read: bool| State::Unused { lacks: lacks.into(), is_read };
        let states: Vec<State> = units.iter().map(|unit| unit.state.clone()).collect();
        let expected = [
            is("a caller", true),
            is("a theorem", false),
            is("a caller: html#a", false),
            State::Done,
            is("a theorem: spec 016 FR16", true),
            open,
        ];
        assert_eq!(states, expected);
        // A lane has to do what is to be written and what nobody has said more about; what is to come holds nobody.
        let of = |is_it: fn(&State) -> bool| {
            states.iter().map(|state| usize::from(is_it(state))).collect::<Vec<_>>()
        };
        assert_eq!(of(State::is_to_do), [1, 1, 0, 0, 0, 1]);
        assert_eq!(of(State::is_to_come), [0, 0, 1, 0, 1, 0]);
        assert_eq!(of(State::is_unread), [0, 1, 1, 0, 0, 0]);
        let said = unused.in_words(&units.iter().collect::<Vec<_>>());
        let lines: Vec<&str> = said.lines().collect();
        assert!(lines[0].starts_with("2 are written, and nothing uses their Lean yet (spec 006 FR17, at 012345678): `cargo xtask callers one`"), "{said}");
        assert!(
            lines[1]
                .starts_with("2 are written, and no theorem says that what runs does what their Lean says"),
            "{said}"
        );
        assert!(lines.len() == 2 && unused.in_words(&[&units[3]]).is_empty(), "{said}");
    }

    /// spec 006 FR17: a change brings no unit whose Lean nothing uses, unless a line says what will, and takes the caller of none; what was so where it starts stays, and so does all of a
    /// text that it counts in another way.
    #[test]
    fn a_change_brings_nothing_that_nothing_uses() {
        let found = Found {
            unasked: vec![
                unasked("one:1", Lacks::Caller),
                unasked("one:2", Lacks::Caller),
                unasked("one:3", Lacks::Later("html#a".into())),
                unasked("one:4", Lacks::Theorem),
                unasked("one:5", Lacks::ToBeProved("spec 016 FR16".into())),
                unasked("one:6", Lacks::Caller),
                unasked("two:1", Lacks::Caller),
            ],
            ..Found::default()
        };
        // Units 1 and 6 were written before, and nothing used 1 then.
        let was_written = [("one", "1"), ("one", "6")].into();
        let before =
            Unused::of(&Found { unasked: vec![unasked("one:1", Lacks::Caller)], ..Found::default() });
        let found_all = found;
        let of = |before: Option<&Unused>, recounted: &str| -> Vec<String> {
            let found = refused(&found_all, &was_written, before, &|text| text == recounted);
            found.into_iter().map(|own| format!("{}: {}", own.path, own.message)).collect()
        };
        let found = of(Some(&before), "");
        let expected = [
            "one: 1 units are written here, and are relations that no theorem ties to what runs: 4 (A.dead). ",
            "one: 1 units are written here, and nothing uses their Lean: 2 (A.dead). ",
            "one: 1 units were used where this change starts, and nothing uses their Lean any more: 6 (A.dead). ",
            "two: 1 units are written here, and nothing uses their Lean: 1 (A.dead). ",
        ];
        assert_eq!(found.len(), expected.len(), "{found:#?}");
        assert!(expected.iter().zip(&found).all(|(expected, own)| own.starts_with(expected)), "{found:#?}");
        // Where Lean goes out, what it alone had used is said, and what is new is refused as ever.
        let of_both = |takes_out: bool| {
            let (left, said) =
                with_what_goes_out(&found_all, &was_written, Some(&before), &|_| false, takes_out);
            (left.len(), said.into_iter().map(|own| own.message).collect::<Vec<_>>())
        };
        assert_eq!(of_both(false), (4, vec![]));
        let (left, said) = of_both(true);
        assert!(left == 3 && said.len() == 1 && said[0].contains("any more: 6 (A.dead)"), "{said:?}");
        // Where nobody knows what nothing used, only what is new is refused.
        assert_eq!(of(None, "two").len(), 2);
        assert_eq!(of(Some(&before), "one").len(), 1);
        // Where the change starts somebody had built a library that is not here, and only that can say what it uses.
        let of = |unknown: &str| Found { unknown: [unknown.to_string()].into(), ..Found::default() };
        let lacking: BTreeSet<String> = ["Pdf".to_string()].into();
        assert_eq!(of("Crypto.Asn1.a").not_here(&lacking), ["Pdf"]);
        assert_eq!(of("Pdf.Fax.fill").not_here(&lacking), [""; 0]);
        assert_eq!(of("Crypto.Asn1.a").not_here(&BTreeSet::new()), [""; 0]);
        let many: Vec<Unasked> = (1..=8).map(|i| unasked(&format!("one:{i}"), Lacks::Caller)).collect();
        let found = refused(&Found { unasked: many, ..Found::default() }, &BTreeSet::new(), None, &|_| false);
        assert!(
            found[0].message.contains("5 (A.dead) and 3 more. A unit is written when"),
            "{}",
            found[0].message
        );
    }

    /// spec 006 FR17: the marks of AV1's text name several units in a line.
    #[test]
    fn a_line_can_mark_several_units() {
        let mut has = Has::default();
        for line in [
            "7.11.3-4 1-2,note-3 lean A.one A.two",
            "B 1 lean A.three",
            "2 1 reader",
            "gives A.one some_element",
        ] {
            has.add_line_of_av1(line).unwrap();
        }
        let units: Vec<&str> = has.0.keys().map(|(_, unit)| unit.as_str()).collect();
        assert_eq!(
            units,
            ["7.11.3/1", "7.11.3/2", "7.11.3/note-3", "7.11.4/1", "7.11.4/2", "7.11.4/note-3", "B/1"]
        );
        assert_eq!(has.0[&("av1-spec".to_string(), "7.11.4/2".to_string())].names.len(), 2);
        // Every line that is in the repository.
        let tree = Tree::load(&Repo::find().unwrap()).unwrap();
        let lines = tree.files[OF_AV1].lines().filter(|line| !line.is_empty() && !line.starts_with('#'));
        let mut all = Has::default();
        lines.for_each(|line| all.add_line_of_av1(line).unwrap());
        assert!(all.0.len() > 200, "{}", all.0.len());
    }

    /// spec 006 FR17: what a `main` uses is asked for, all the way down and also through what is compiled for a recursive definition; a test's use, a theorem and a definition that only its own
    /// kind calls ask for nothing, and neither does a test that the program itself runs. What a theorem says of Lean that is asked for says what that does.
    #[test]
    fn a_program_asks_for_what_it_uses() {
        let repo = Repo::find().unwrap();
        let stock = Stock::find(&repo).unwrap();
        let place = std::env::temp_dir().join(format!("lean-web-asked-{}", std::process::id()));
        let modules = [
            (
                "Net.Http",
                "namespace Net\ndef step (n : Nat) : Nat := n + 1\n\
                 def loop : Nat → Nat\n  | 0 => 0\n  | n + 1 => step (loop n)\n\
                 def dead : Nat → Nat\n  | 0 => 0\n  | n + 1 => dead n\ndef besideDead := dead 3\n\
                 structure Shape where\n  size : Nat\n  color : Nat\ndef area (s : Shape) : Nat := s.size\n\
                 def Holds (n m : Nat) : Prop := m = n\ndef twice (n : Nat) : Nat := n + n\ndef Never (n m : Nat) : Prop := m = twice n\n\
                 def slow (n : Nat) : Nat := n\ndef unsaid (n : Nat) : Nat := n\n\
                 structure Lawful (f : Nat → Nat) : Prop where\n  zero : f 0 = 0\nstructure Unkept (f : Nat → Nat) : Prop where\n  zero : f 0 = 0\n\
                 theorem loop_is_lawful : Lawful loop := ⟨rfl⟩\n\
                 theorem loop_holds : Holds 0 (loop 0) := rfl\ntheorem never_holds : Never 0 (dead 0) := rfl\n\
                 theorem loop_is_slow : ∀ n, loop n = slow n\n  | 0 => rfl\n  | n + 1 => by simp [loop, step, slow, loop_is_slow n]\n\
                 end Net\n",
            ),
            (
                "Net.Said",
                "import Net.Http\nnamespace Net\n\
                 inductive Taken : Nat → Prop where\n  | zero : Taken 0\ntheorem loop_if_taken (n : Nat) (_ : Taken n) : loop 0 = 0 := rfl\n\
                 inductive Hidden : Nat → Prop where\n  | zero : Hidden 0\ndef Good (f : Nat → Nat) : Prop := ∀ n, Hidden n → f 0 = 0\ntheorem loop_is_good : Good loop := fun _ _ => rfl\n\
                 inductive Given : Nat → Prop where\n  | zero : Given 0\ninductive Kept : Nat → Prop where\n  | mk (n : Nat) : Kept n\n\
                 structure Both (f : Nat → Nat) : Prop where\n  one : ∀ n, Given n → f 0 = 0\n  two : Kept (f 0)\ntheorem loop_has_both : Both loop := ⟨fun _ _ => rfl, .mk _⟩\n\
                 inductive Bad : Nat → Prop where\n  | one : Bad 1\ntheorem loop_is_not_bad : ¬ Bad (loop 0) := by intro h; cases h\n\
                 inductive Even : Nat → Prop where\n  | zero : Even 0\ntheorem loop_tells : loop 0 = 0 ↔ Even 0 := ⟨fun _ => .zero, fun _ => rfl⟩\n\
                 inductive Odd : Nat → Prop where\n  | one : Odd 1\ntheorem loop_refuses : loop 0 = 0 ↔ ¬ Odd 0 := ⟨fun _ => (nomatch ·), fun _ => rfl⟩\n\
                 inductive Steps : Nat → Nat → Prop where\n  | mk (n : Nat) : Steps n (loop n)\n\
                 inductive Stays : Nat → Prop where\n  | zero : Stays 0\ntheorem loop_stays (n : Nat) (_ : Stays n) : Stays (loop 0) := .zero\n\
                 def outside : Nat := 3\ninductive Inner : Nat → Prop where\n  | zero : Inner 0\nstructure Outer (f : Nat → Nat) : Prop where\n  inner : Inner (f 0)\n  size : f 0 < outside\ntheorem loop_inner (h : Outer loop) : Inner (loop 0) := h.inner\n\
                 def unheard (n : Nat) : Nat := n\ntheorem both_of_unheard (_ : loop 0 = 0) : Both unheard := ⟨fun _ _ => rfl, .mk _⟩\n\
                 def entry (n : Nat) : Nat := n\ndef ByEntry (f : Nat → Nat) : Prop := Holds (f 0) (entry 0)\ntheorem loop_by_entry : ByEntry loop := rfl\n\
                 theorem loop_steps (n r : Nat) (_ : Taken n) (h : loop n = r) : ∃ m, m = r ∧ Steps n m := ⟨r, rfl, h ▸ .mk n⟩\n\
                 end Net\n",
            ),
            ("Net.Examples", "namespace Net\ndef shown : Nat := 5\ndef unseen : Nat := 6\nend Net\n"),
            (
                "Net.HttpTest",
                "import Net.Http\nimport Net.Examples\nnamespace Net\ntheorem unsaid_is_loop : loop 0 = unsaid 0 := rfl\ndef ofTest := dead 1\n\
                 theorem tried : shown = 5 := rfl\nend Net\n",
            ),
            ("Host.Test.State", "namespace Host\ndef load (n : Nat) : Nat := n\nend Host\n"),
            (
                "Net.Run.Main",
                "import Net.Said\nimport Net.HttpTest\nimport Host.Test.State\n\
                 def main : IO Unit := IO.println (Net.loop 2 + Net.area ⟨1, 2⟩ + Net.ofTest + Host.load 1)\n",
            ),
        ];
        let mut built = Vec::new();
        for (name, text) in modules {
            let source = place.join(name.replace('.', "/")).with_extension("lean");
            std::fs::create_dir_all(source.parent().unwrap()).unwrap();
            std::fs::write(&source, text).unwrap();
            let mut lean = stock.command(&repo, &stock.program("lean"), &place);
            lean.arg("--root").arg(&place).arg(&source).arg("-o").arg(source.with_extension("olean"));
            lean.arg("-i").arg(source.with_extension("ilean"));
            repo::output(&mut lean).unwrap();
            built.push(Module::new(&format!("subprojects/net/lean/{}.lean", name.replace('.', "/")), text));
        }
        let program = stock.compiled(&repo, PROGRAM).unwrap();
        let judged = judge(&repo, &stock, &program, &place, &built).unwrap();
        std::fs::remove_dir_all(&place).unwrap();
        let names = judged.by_name();
        for (name, asks) in [
            ("main", Asks::Asked),
            ("Net.loop", Asks::Asked),
            ("Net.step", Asks::Asked),
            ("Net.Shape", Asks::Asked),
            ("Net.Shape.color", Asks::Asked),
            ("Net.area", Asks::Asked),
            ("Net.loop_holds", Asks::Asked),
            ("Net.Holds", Asks::Proved),
            // What a theorem says of the program in several fields, each of them; and what no theorem says of it, though its own fields do.
            ("Net.Lawful.zero", Asks::Proved),
            ("Net.Unkept", Asks::Unproved),
            ("Net.Unkept.zero", Asks::Unproved),
            ("Net.slow", Asks::Proved),
            ("Net.dead", Asks::Nothing),
            ("Net.besideDead", Asks::Nothing),
            ("Net.Never", Asks::Unproved),
            // What only such a relation is made of waits for the same theorem.
            ("Net.twice", Asks::Unproved),
            ("Net.never_holds", Asks::Nothing),
            ("Net.unsaid", Asks::Nothing),
            ("Net.ofTest", Asks::Nothing),
            // The host of test262 is no test, though its directory is called so.
            ("Host.load", Asks::Asked),
            // A relation is tied to what runs by what a theorem comes to, also behind `∃` and `∧` and on one side of `↔`, and not by what it takes for granted: that can be one that nothing fulfills. Neither does it help to put that in other words, a
            // definition or a structure, for these are looked through on both sides.
            ("Net.Steps", Asks::Proved),
            ("Net.Taken", Asks::Unproved),
            ("Net.Good", Asks::Proved),
            ("Net.Hidden", Asks::Unproved),
            ("Net.Both", Asks::Proved),
            ("Net.Kept", Asks::Proved),
            ("Net.Given", Asks::Unproved),
            // That something is not so says the same as that it's no such thing where that is so: nothing.
            ("Net.Bad", Asks::Unproved),
            ("Net.Even", Asks::Proved),
            ("Net.Odd", Asks::Proved),
            // One that goes on holding is one that nothing has to fulfill either, and so is one that is only taken out of what was taken for granted.
            ("Net.Stays", Asks::Unproved),
            ("Net.Inner", Asks::Unproved),
            ("Net.Outer", Asks::Unproved),
            ("Net.outside", Asks::Unproved),
            // What a relation is said of is no part of it, and what stands in its own words is.
            ("Net.unheard", Asks::Nothing),
            ("Net.entry", Asks::Proved),
            // What a text gives as an example is there for the tests.
            ("Net.shown", Asks::Asked),
            ("Net.unseen", Asks::Nothing),
        ] {
            assert_eq!(names.get(name), Some(&asks), "{name}");
        }
        // With its lines, by which a comment is known to be about it.
        let at = |line: usize| {
            judged.at("Net.Http", line).iter().map(|own| (own.name.as_str(), own.asks)).collect::<Vec<_>>()
        };
        assert_eq!(at(4), [("Net.loop", Asks::Asked)]);
        assert_eq!(at(8), [("Net.dead", Asks::Nothing)]);
    }
}
