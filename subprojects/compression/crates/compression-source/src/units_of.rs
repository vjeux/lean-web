//! The units of the sources (spec 004 FR25): a function or a table that a browser comes to, by its name. A file in which there is none has a line in `xtask/coverage.toml` that says why; without one `cargo xtask
//! coverage` counts it as one that nobody has read.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use anyhow::{Context as _, Result, ensure};
use units::sentences::{Form, Passage};
use units::{Counted, Inputs, Kind, Said, Unit};

use crate::compile::{Library, PACKAGE};
use crate::scan::{self, Is, Item, Language};
use crate::texts::{TEXTS, Text, ZSTANDARD};

/// What a function waits for, and what a table does.
const STEPS: &str = "its steps in Lean";
const VALUES: &str = "its values in Lean";

/// Why something does not count that has no reason of its own.
const THROUGH_NOTHING: &str =
    "nothing that a browser or Node does reaches it: only what does not count calls it";

/// A function by its file and its place in that.
type Place = (String, usize);

/// What stands in the files of a text, read once each.
struct Files<'a> {
    source: &'a Path,
    items: BTreeMap<String, Vec<Item>>,
}

impl Files<'_> {
    fn items(&mut self, file: &str) -> Result<&[Item]> {
        if !self.items.contains_key(file) {
            let path = self.source.join(file);
            let bytes = std::fs::read(&path).with_context(|| format!("reading {}", path.display()))?;
            let items = scan::items(&String::from_utf8_lossy(&bytes), Language::of(file));
            self.items.insert(file.to_string(), items);
        }
        Ok(&self.items[file])
    }

    /// Whether a line of a file begins a type, or says what is derived for it.
    fn is_a_type(&self, file: &str, line: usize) -> Result<bool> {
        let text =
            std::fs::read_to_string(self.source.join(file)).with_context(|| format!("reading {file}"))?;
        let line = text.lines().nth(line.saturating_sub(1)).unwrap_or_default().trim_start();
        let words = line.split(|c: char| !c.is_alphanumeric()).collect::<Vec<_>>();
        Ok(line.starts_with("#[derive") || ["struct", "enum"].iter().any(|word| words.contains(word)))
    }

    /// The function or table that has a line of a file, by its number among them.
    fn at(&mut self, file: &str, line: usize) -> Result<Option<Place>> {
        let found = self.items(file)?.iter().position(|item| (item.first..=item.last).contains(&line));
        Ok(found.map(|i| (file.to_string(), i)))
    }
}

/// The text of these inputs, each with its files in their order.
pub fn read(inputs: &Inputs) -> Result<Vec<Counted>> {
    let zig = inputs.iter().find(|(name, _)| name == PACKAGE).map(|(_, directory)| directory);
    let scratch = std::env::temp_dir().join(format!("compression-source-{}", std::process::id()));
    let mut out = Vec::new();
    for (name, source) in inputs.iter().filter(|(name, _)| name != PACKAGE) {
        let text =
            TEXTS.iter().find(|text| text.name == name).with_context(|| format!("no source `{name}`"))?;
        let zig = zig.with_context(|| format!("no `--input {PACKAGE}=…`"))?;
        out.extend(of(text, source, zig, &scratch.join(name)).with_context(|| name.clone())?);
    }
    // What a compiler wrote is of no use to anybody else.
    std::fs::remove_dir_all(&scratch).ok();
    Ok(out)
}

/// A path in a folder of the source, without the steps back that an `#include` has.
fn inside(folder: &str, file: &str) -> String {
    let mut path: Vec<&str> = Vec::new();
    for part in folder.split('/').chain(file.split('/')).filter(|part| !part.is_empty() && *part != ".") {
        if part == ".." {
            path.pop();
        } else {
            path.push(part);
        }
    }
    path.join("/")
}

/// Functions and tables, each with what it uses of the same source.
type Used = BTreeMap<Place, BTreeSet<Place>>;

fn of(text: &Text, source: &Path, zig: &Path, scratch: &Path) -> Result<Vec<Counted>> {
    let mut files = Files { source, items: BTreeMap::new() };
    // What the compilers come to.
    let mut found = Used::new();
    let mut left: Vec<Place> = Vec::new();
    for file in text.own {
        for i in 0..files.items(file)?.len() {
            left.push((file.to_string(), i));
            found.insert((file.to_string(), i), BTreeSet::new());
        }
    }
    for (n, used) in text.used.iter().enumerate() {
        let folder = used.library.folder();
        let linked = used.library.read(source, zig, &scratch.join(n.to_string()))?;
        let starts: Vec<String> = used
            .starts
            .iter()
            .map(|start| linked.ends_with(start, matches!(used.library, Library::C(_))))
            .collect::<Result<_>>()?;
        let reached = linked.from(&starts);
        let is_known = |name: &&String| {
            let is_c = matches!(used.library, Library::C(_));
            let is_one = |own: &&str| if is_c { *name == own } else { name.contains(own) };
            name.starts_with("llvm.") || used.others.iter().any(is_one)
        };
        let unknown: Vec<&str> =
            reached.of_others.iter().filter(|name| !is_known(name)).map(String::as_str).collect();
        ensure!(unknown.is_empty(), "nobody says whose these are, which it calls: {}", unknown.join(", "));
        let mut place_of = |(file, line): &(String, usize)| -> Result<Option<Place>> {
            // What stands in a header of the compiler or in a library of the language.
            let path = inside(folder, file);
            if file.starts_with('/') || file.starts_with("library/") || !source.join(&path).is_file() {
                return Ok(None);
            }
            let found = files.at(&path, *line)?;
            // What Rust derives stands at its attribute or at the type, and has no words of its own.
            let is_derived = Language::of(&path) == Language::Rust && files.is_a_type(&path, *line)?;
            ensure!(
                found.is_some() || is_derived,
                "{path}:{line} is reached, and nobody finds a function or a table there"
            );
            Ok(found)
        };
        for start in &starts {
            let place = linked.place(start).with_context(|| format!("nobody says where `{start}` is"))?;
            left.extend(place_of(&place)?);
        }
        for (place, uses) in &reached.places {
            let Some(own) = place_of(place)? else { continue };
            let uses: BTreeSet<Place> =
                uses.iter().map(&mut place_of).filter_map(Result::transpose).collect::<Result<_>>()?;
            found.entry(own).or_default().extend(uses);
        }
    }
    let zstandard = ZSTANDARD.iter().find(|(name, _)| *name == text.name).map(|(_, folder)| *folder);
    for (file, names) in text.followed {
        let path = inside(zstandard.unwrap_or_default(), file);
        for name in *names {
            let at = files.items(&path)?.iter().position(|item| item.name == *name);
            let at = at.with_context(|| format!("no function `{name}` in {path}"))?;
            left.push((path.clone(), at));
            found.entry((path.clone(), at)).or_default();
        }
    }
    let is_followed =
        |file: &str| text.followed.iter().any(|(own, _)| file == inside(zstandard.unwrap_or_default(), own));
    let is_of_a_standard = |file: &str| text.of_a_standard.iter().any(|start| file.starts_with(start));
    found.retain(|(file, _), _| !is_of_a_standard(file) || is_followed(file));
    let names = names(&found, &files)?;
    let why = closed(text, &found, &files)?;
    // What it comes to with the settings that it has.
    let mut open: BTreeSet<Place> = BTreeSet::new();
    while let Some(place) = left.pop() {
        if found.contains_key(&place) && !why.contains_key(&place) && open.insert(place.clone()) {
            left.extend(found[&place].iter().cloned());
        }
    }
    let mut all: BTreeMap<String, Vec<Said>> = BTreeMap::new();
    for (place, uses) in &found {
        let (file, i) = place;
        let own = if open.contains(place) {
            let uses = uses.iter().filter(|other| *other != place && open.contains(*other));
            said(
                text.name,
                &names[place],
                &files.items[file][*i],
                uses.map(|other| names[other].clone()).collect(),
            )
        } else {
            nothing(text, &names[place], why.get(place).copied().unwrap_or(THROUGH_NOTHING))
        };
        all.entry(file.clone()).or_default().push(own);
    }
    let counted =
        |(file, units)| Counted { text: text.name.to_string(), cited: text.name.to_string(), file, units };
    Ok(all.into_iter().map(counted).collect())
}

/// What each is called: by its own name, and with its file behind that where two of the text have it. A name of Rust has its modules before it.
fn names(found: &Used, files: &Files) -> Result<BTreeMap<Place, String>> {
    let own = |(file, i): &Place| -> String {
        let name = &files.items[file][*i].name;
        match Language::of(file) {
            Language::C => name.clone(),
            Language::Rust => {
                let path = file.rsplit_once("/src/").map_or(&file[..], |(_, path)| path);
                let path = path.trim_end_matches(".rs").trim_end_matches("/mod").replace('/', "::");
                if path == "lib" { name.clone() } else { format!("{path}::{name}") }
            }
        }
    };
    let mut times: BTreeMap<String, usize> = BTreeMap::new();
    found.keys().for_each(|place| *times.entry(own(place)).or_default() += 1);
    let named = |place: &Place| {
        let name = own(place);
        let name = if times[&name] > 1 { format!("{name} ({})", place.0) } else { name };
        (place.clone(), name)
    };
    let names: BTreeMap<Place, String> = found.keys().map(named).collect();
    let all: BTreeSet<&String> = names.values().collect();
    ensure!(all.len() == names.len(), "two functions have one name");
    Ok(names)
}

fn said(text: &str, name: &str, item: &Item, uses: Vec<String>) -> Said {
    let (kind, waits) = match item.is {
        Is::Function => (Kind::Algorithm, STEPS),
        Is::Table => (Kind::Table, VALUES),
    };
    let mut passage = Passage::default();
    passage.push(&item.text, Form::Code);
    passage.is_of(kind, waits);
    let unit = Unit {
        text: text.to_string(),
        unit: name.to_string(),
        kind,
        waits: vec![waits.to_string()],
        uses: uses.clone(),
        excluded: None,
    };
    let uses = vec![uses.into_iter().collect()];
    Said { unit, section: name.to_string(), passage, uses, ..Said::default() }
}

/// Why some of what is found does not count. A name that is for nothing there is an error: whoever wrote it meant something.
fn closed(text: &Text, found: &Used, files: &Files) -> Result<BTreeMap<Place, &'static str>> {
    let mut out = BTreeMap::new();
    for (why, names) in text.closed {
        for name in *names {
            let is_one = |(file, i): &&Place| file == name || files.items[file][*i].name == *name;
            let own: Vec<Place> = found.keys().filter(is_one).cloned().collect();
            ensure!(!own.is_empty(), "`{name}` is left out, and nothing comes to it");
            out.extend(own.into_iter().map(|place| (place, *why)));
        }
    }
    Ok(out)
}

/// A function or a table that does not count.
fn nothing(text: &Text, name: &str, why: &str) -> Said {
    let unit = Unit {
        text: text.name.to_string(),
        unit: name.to_string(),
        kind: Kind::Algorithm,
        excluded: Some(why.to_string()),
        ..Unit::default()
    };
    Said { unit, section: name.to_string(), ..Said::default() }
}
