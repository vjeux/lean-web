//! The units of the sources (spec 004 FR25): a function or a table that a browser comes to, by its name, and the constants and macros that it has names of. A file in which there is none has a line in
//! `xtask/coverage.toml` that says why; without one `cargo xtask coverage` counts it as one that nobody has read.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use anyhow::{Context as _, Result, ensure};
use processors::in_parallel;
use units::sentences::{Form, Passage};
use units::{Counted, Inputs, Kind, Said, Unit};

use crate::compile::{Library, PACKAGE, inside};
use crate::macros::{Asked, Macro, Preprocessed};
use crate::scan::{self, Is, Item, Language, words};
use crate::texts::{TEXTS, Text, Used};

/// What a function waits for, and what a table or a constant does.
const STEPS: &str = "its steps in Lean";
const VALUES: &str = "its values in Lean";

/// Why something does not count that has no reason of its own.
const THROUGH_NOTHING: &str =
    "nothing that a browser or Node does reaches it: only what does not count calls it";

/// A function, a table or a macro by its file and its place in that.
type Place = (String, usize);

/// What stands in the files of a text, read once each.
struct Files<'a> {
    source: &'a Path,
    items: BTreeMap<String, Vec<Item>>,
}

impl Files<'_> {
    fn items(&mut self, file: &str) -> Result<&mut Vec<Item>> {
        if !self.items.contains_key(file) {
            let path = self.source.join(file);
            let bytes = std::fs::read(&path).with_context(|| format!("reading {}", path.display()))?;
            let items = scan::items(&String::from_utf8_lossy(&bytes), Language::of(file));
            self.items.insert(file.to_string(), items);
        }
        Ok(self.items.get_mut(file).expect("the file that is read"))
    }

    fn of(&self, (file, i): &Place) -> &Item {
        &self.items[file][*i]
    }

    /// Whether a line of a file begins a type, or says what is derived for it.
    fn is_a_type(&self, file: &str, line: usize) -> Result<bool> {
        let text =
            std::fs::read_to_string(self.source.join(file)).with_context(|| format!("reading {file}"))?;
        let line = text.lines().nth(line.saturating_sub(1)).unwrap_or_default().trim_start();
        let words = line.split(|c: char| !c.is_alphanumeric()).collect::<Vec<_>>();
        Ok(line.starts_with("#[derive") || ["struct", "enum"].iter().any(|word| words.contains(word)))
    }

    /// The function or table that has a line of a file, by its number among what stands there.
    fn at(&mut self, file: &str, line: usize) -> Result<Option<Place>> {
        let is_one = |item: &Item| {
            matches!(item.is, Is::Function | Is::Table) && (item.first..=item.last).contains(&line)
        };
        let found = self.items(file)?.iter().position(is_one);
        Ok(found.map(|i| (file.to_string(), i)))
    }

    /// The place of a macro, which gets one by its line.
    fn of_a_macro(&mut self, own: &Macro) -> Result<Place> {
        let file = own.file.clone().context("a macro of no file")?;
        let items = self.items(&file)?;
        let is = if own.has_parameters() { Is::MacroWithParameters } else { Is::Macro };
        let at = items.iter().position(|item| item.is == is && item.first == own.line);
        let at = at.unwrap_or_else(|| {
            let (first, text) = (own.line, own.text.clone());
            items.push(Item { name: own.name.clone(), is, first, last: first, text });
            items.len() - 1
        });
        Ok((file, at))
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

/// What is found, each with what it uses of the same source.
type Found = BTreeMap<Place, BTreeSet<Place>>;

/// What a compiler says that the calls of the browser come to in a library.
fn reached(used: &Used, linked: &crate::graph::Linked, files: &mut Files<'_>) -> Result<(Vec<Place>, Found)> {
    let is_c = matches!(used.library, Library::C(_));
    let starts: Vec<String> =
        used.starts.iter().map(|start| linked.ends_with(start, is_c)).collect::<Result<_>>()?;
    let reached = linked.from(&starts);
    let is_known = |name: &&String| {
        let is_one = |own: &&str| if is_c { *name == own } else { name.contains(own) };
        name.starts_with("llvm.") || used.others.iter().any(is_one)
    };
    let unknown: Vec<&str> =
        reached.of_others.iter().filter(|name| !is_known(name)).map(String::as_str).collect();
    ensure!(unknown.is_empty(), "nobody says whose these are, which it calls: {}", unknown.join(", "));
    let mut place_of = |(file, line): &(String, usize)| -> Result<Option<Place>> {
        // What stands in a header of the compiler or in a library of the language.
        let path = inside(used.library.folder(), file);
        if file.starts_with('/') || file.starts_with("library/") || !files.source.join(&path).is_file() {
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
    let mut first = Vec::new();
    for start in &starts {
        let place = linked.place(start).with_context(|| format!("nobody says where `{start}` is"))?;
        first.extend(place_of(&place)?);
    }
    let mut found = Found::new();
    for (place, uses) in &reached.places {
        let Some(own) = place_of(place)? else { continue };
        let uses: BTreeSet<Place> =
            uses.iter().map(&mut place_of).filter_map(Result::transpose).collect::<Result<_>>()?;
        found.entry(own).or_default().extend(uses);
    }
    Ok((first, found))
}

/// The constants of some files, by their names without the type or the class that has them.
#[derive(Default)]
struct Constants {
    of: BTreeMap<String, Vec<(Option<String>, Place)>>,
    /// What each class is made from.
    bases: BTreeMap<String, Vec<String>>,
}

impl Constants {
    fn add(&mut self, name: &str, place: Place) {
        let (of, name) = name.rsplit_once("::").map_or((None, name), |(of, name)| (Some(of), name));
        self.of.entry(name.to_string()).or_default().push((of.map(str::to_string), place));
    }

    /// Those that a text names, whose value a compiler puts in their place. Of several with one name it is that of its type or class, or of what this is made from, and then that of its own file.
    fn named_by(&self, item: &Item, file: &str) -> Vec<Place> {
        let own = item.name.rsplit_once("::").map(|(own, _)| own);
        let is_c = Language::of(file) == Language::C;
        let around: Vec<&str> = own
            .into_iter()
            .chain(own.and_then(|own| self.bases.get(own)).into_iter().flatten().map(String::as_str))
            .collect();
        let mut found = Vec::new();
        for (word, behind) in words(&item.text) {
            let Some(places) = self.of.get(word) else { continue };
            let before = &item.text[..item.text.len() - behind.len() - word.len()];
            let of = before.strip_suffix("::").map(|before| {
                let from = before.rfind(|c: char| !(c.is_alphanumeric() || c == '_')).map_or(0, |at| at + 1);
                &before[from..]
            });
            // In C++ a member needs no name before it, and in Rust it has one, or `Self`.
            let of: Vec<&str> = match of {
                Some("Self") => own.into_iter().collect(),
                Some(of) => vec![of],
                None if is_c => around.clone(),
                None => vec![],
            };
            let of_one = of
                .iter()
                .map(|of| places.iter().filter(|(own, _)| own.as_deref() == Some(*of)).collect::<Vec<_>>());
            let free = places.iter().filter(|(own, _)| own.is_none());
            let (here, elsewhere): (Vec<_>, Vec<_>) = free.partition(|(_, place)| place.0 == file);
            let one = of_one.chain([here, elsewhere]).find(|own| !own.is_empty());
            found.extend(one.into_iter().flatten().map(|(_, place)| place.clone()));
        }
        found
    }
}

/// What else the texts of these need that no compiler shows: macros and constants, and what these need in turn. A text in C is then the one that is compiled.
fn with_names(
    found: &mut Found,
    preprocessed: &[Preprocessed],
    files: &mut Files<'_>,
    is_closed: &(impl Fn(&str) -> bool + Sync),
) -> Result<()> {
    let of_c: BTreeSet<String> =
        preprocessed.iter().flat_map(Preprocessed::files).map(str::to_string).collect();
    let is_rust = |file: &String| Language::of(file) == Language::Rust;
    let of_rust: BTreeSet<String> = found.keys().map(|(file, _)| file.clone()).filter(is_rust).collect();
    let of_rust = sources_beside(files.source, &of_rust)?;
    let mut all = Constants::default();
    for file in of_c.iter().chain(&of_rust) {
        let is_compiled = |item: &Item| {
            is_rust(file) || preprocessed.iter().any(|own| own.has(file, item.first, item.last))
        };
        for (i, item) in files.items(file)?.iter().enumerate() {
            if item.is != Is::Table || !is_compiled(item) {
                continue;
            }
            all.add(&item.name, (file.clone(), i));
        }
        if !is_rust(file) {
            let path = files.source.join(file);
            let text = std::fs::read(&path).with_context(|| format!("reading {}", path.display()))?;
            all.bases.extend(scan::bases(&String::from_utf8_lossy(&text)));
        }
    }
    let mut left: Vec<Place> =
        found.keys().filter(|(file, _)| of_c.contains(file) || is_rust(file)).cloned().collect();
    while !left.is_empty() {
        let asked = |place: &Place| {
            let Item { first, last, text, .. } = files.of(place).clone();
            Asked { file: place.0.clone(), first, last, text }
        };
        let is_one = |place: &&Place| {
            of_c.contains(&place.0) && matches!(files.of(place).is, Is::Function | Is::Table)
        };
        let texts: Vec<(Place, Asked)> =
            left.iter().filter(is_one).map(|place| (place.clone(), asked(place))).collect();
        let only: Vec<Asked> = texts.iter().map(|(_, own)| own.clone()).collect();
        let answers = in_parallel(preprocessed, |own| own.in_force(&only, is_closed));
        let mut next: Vec<Place> = Vec::new();
        for (place, own) in &texts {
            let mut is_there = false;
            for answer in answers.iter().filter_map(|answer| answer.get(own)) {
                is_there = true;
                files.items(&place.0)?[place.1].text.clone_from(&answer.text);
                let is_one = |own: &&Macro| !own.is_for_the_compiler(&answer.used);
                for one in answer.used.iter().filter(is_one) {
                    let other = files.of_a_macro(one)?;
                    if !found.contains_key(&other) {
                        next.push(other.clone());
                        found.insert(other.clone(), BTreeSet::new());
                    }
                    found.entry(place.clone()).or_default().insert(other);
                }
            }
            ensure!(is_there, "{}:{} is in no file that is compiled", own.file, own.first);
        }
        for place in &left {
            for other in all.named_by(files.of(place), &place.0).iter().filter(|other| *other != place) {
                if !found.contains_key(other) {
                    next.push(other.clone());
                    found.insert(other.clone(), BTreeSet::new());
                }
                found.entry(place.clone()).or_default().insert(other.clone());
            }
        }
        left = next;
    }
    Ok(())
}

/// The files of the crates that these are of.
fn sources_beside(source: &Path, files: &BTreeSet<String>) -> Result<BTreeSet<String>> {
    let folders: BTreeSet<&str> = files.iter().filter_map(|file| Some(file.split_once("/src/")?.0)).collect();
    let mut left: Vec<String> = folders.into_iter().map(|folder| format!("{folder}/src")).collect();
    let mut out = BTreeSet::new();
    while let Some(folder) = left.pop() {
        for entry in std::fs::read_dir(source.join(&folder)).with_context(|| format!("reading {folder}"))? {
            let entry = entry?;
            let path = format!("{folder}/{}", entry.file_name().to_string_lossy());
            if source.join(&path).is_dir() {
                left.push(path);
            } else if path.ends_with(".rs") {
                out.insert(path);
            }
        }
    }
    Ok(out)
}

fn of(text: &Text, source: &Path, zig: &Path, scratch: &Path) -> Result<Vec<Counted>> {
    let mut files = Files { source, items: BTreeMap::new() };
    // What the compilers come to.
    let mut found = Found::new();
    let mut left: Vec<Place> = Vec::new();
    for file in text.own {
        for i in 0..files.items(file)?.len() {
            left.push((file.to_string(), i));
            found.insert((file.to_string(), i), BTreeSet::new());
        }
    }
    let is_closed = |name: &str| text.closed.iter().any(|(_, names)| names.contains(&name));
    // The headers that these need are not here. So what the preprocessor would ask for is not there either, and that is a build for Linux.
    let alone = |file: &&str| -> Result<Preprocessed> {
        let bytes = std::fs::read(source.join(file)).with_context(|| format!("reading {file}"))?;
        Ok(Preprocessed::alone(file, &String::from_utf8_lossy(&bytes)))
    };
    let alone: Vec<Preprocessed> = text.own.iter().map(alone).collect::<Result<_>>()?;
    with_names(&mut found, &alone, &mut files, &is_closed)?;
    for (n, used) in text.used.iter().enumerate() {
        let (linked, preprocessed) = used.library.read(source, zig, &scratch.join(n.to_string()))?;
        let (first, mut own) = reached(used, &linked, &mut files)?;
        left.extend(first);
        for (file, names) in used.followed {
            let path = inside(used.library.folder(), file);
            for name in *names {
                let at = files.items(&path)?.iter().position(|item| item.name == *name);
                let at = at.with_context(|| format!("no function `{name}` in {path}"))?;
                left.push((path.clone(), at));
                own.entry((path.clone(), at)).or_default();
            }
        }
        let is_followed =
            |file: &str| used.followed.iter().any(|(own, _)| file == inside(used.library.folder(), own));
        let counts =
            |file: &str| is_followed(file) || !text.of_a_standard.iter().any(|start| file.starts_with(start));
        own.retain(|(file, _), _| counts(file));
        with_names(&mut own, &preprocessed, &mut files, &is_closed)?;
        own.retain(|(file, _), _| counts(file));
        for (place, uses) in own {
            found.entry(place).or_default().extend(uses);
        }
    }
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
        let own = if open.contains(place) {
            let uses = uses.iter().filter(|other| *other != place && open.contains(*other)).collect();
            said(text.name, place, uses, &names, &files)
        } else {
            nothing(text, &names[place], why.get(place).copied().unwrap_or(THROUGH_NOTHING))
        };
        all.entry(place.0.clone()).or_default().push(own);
    }
    let counted =
        |(file, units)| Counted { text: text.name.to_string(), cited: text.name.to_string(), file, units };
    Ok(all.into_iter().map(counted).collect())
}

/// What each is called: by its own name, with a number where its file has it several times, and with its file behind that where two of the text have it. A name of Rust has its modules before it.
fn names(found: &Found, files: &Files<'_>) -> Result<BTreeMap<Place, String>> {
    let own = |place: &Place| -> String {
        let item = files.of(place);
        let is_macro =
            |own: &Place| own.0 == place.0 && matches!(files.of(own).is, Is::Macro | Is::MacroWithParameters);
        let before = |own: &&Place| {
            is_macro(own) && files.of(own).name == item.name && files.of(own).first < item.first
        };
        let name = match if is_macro(place) { found.keys().filter(before).count() } else { 0 } {
            0 => item.name.clone(),
            count => format!("{} ({})", item.name, count + 1),
        };
        match Language::of(&place.0) {
            Language::C => name,
            Language::Rust => {
                let path = place.0.rsplit_once("/src/").map_or(&place.0[..], |(_, path)| path);
                let path = path.trim_end_matches(".rs").trim_end_matches("/mod").replace('/', "::");
                if path == "lib" { name } else { format!("{path}::{name}") }
            }
        }
    };
    let own: BTreeMap<&Place, String> = found.keys().map(|place| (place, own(place))).collect();
    let mut times: BTreeMap<&str, usize> = BTreeMap::new();
    own.values().for_each(|name| *times.entry(name).or_default() += 1);
    let named = |(place, name): (&&Place, &String)| {
        let name = if times[&name[..]] > 1 { format!("{name} ({})", place.0) } else { name.clone() };
        ((*place).clone(), name)
    };
    let names: BTreeMap<Place, String> = own.iter().map(named).collect();
    let mut seen = BTreeSet::new();
    let twice = names.values().find(|name| !seen.insert(*name));
    ensure!(twice.is_none(), "two have the name `{}`", twice.map_or("", String::as_str));
    Ok(names)
}

fn said(
    text: &str,
    place: &Place,
    uses: BTreeSet<&Place>,
    names: &BTreeMap<Place, String>,
    files: &Files<'_>,
) -> Said {
    let item = files.of(place);
    let (kind, waits) = match item.is {
        Is::Function | Is::MacroWithParameters => (Kind::Algorithm, STEPS),
        Is::Table => (Kind::Table, VALUES),
        Is::Macro => (Kind::Definition, VALUES),
    };
    // Whoever reads it has the names that it cannot be read without.
    let is_a_name = |other: &&&Place| files.of(other).is != Is::Function;
    let with: Vec<&str> = uses.iter().filter(is_a_name).map(|other| &names[*other][..]).collect();
    let with = if with.is_empty() { String::new() } else { format!("\n// with {}", with.join(", ")) };
    let mut passage = Passage::default();
    passage.push(&format!("{}{with}", item.text), Form::Code);
    passage.is_of(kind, waits);
    let uses: Vec<String> = uses.into_iter().map(|other| names[other].clone()).collect();
    let unit = Unit {
        text: text.to_string(),
        unit: names[place].clone(),
        kind,
        waits: vec![waits.to_string()],
        uses: uses.clone(),
        excluded: None,
    };
    let uses = vec![uses.into_iter().collect()];
    Said { unit, section: names[place].clone(), passage, uses, ..Said::default() }
}

/// Why some of what is found does not count. A name that is for nothing there is an error: whoever wrote it meant something.
fn closed(text: &Text, found: &Found, files: &Files<'_>) -> Result<BTreeMap<Place, &'static str>> {
    let mut out = BTreeMap::new();
    for (why, names) in text.closed {
        for name in *names {
            let is_one = |place: &&Place| place.0 == *name || files.of(place).name == *name;
            let own: Vec<Place> = found.keys().filter(is_one).cloned().collect();
            ensure!(!own.is_empty(), "`{name}` is left out, and nothing comes to it");
            out.extend(own.into_iter().map(|place| (place, *why)));
        }
    }
    Ok(out)
}

/// What does not count, with its reason.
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
