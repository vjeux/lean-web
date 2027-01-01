#![forbid(unsafe_code)]
//! `net-gen gen [--check]`: the messages of the network protocols as Lean, from the notations of their pinned texts (spec 069 FR1, FR2;
//! spec 003 FR8). `--check` holds the files to the texts, and the texts to the library: every change of what is read is noticed, and what
//! the library quotes is where it says.

mod codes;
mod examples;
mod grammar;
mod layout;
mod lean;
mod names;
mod packets;
mod pages;
mod registries;
mod tls;
mod traces;
mod whole;

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use anyhow::{Context as _, Result, bail};
use rfc_text::changes::unnoticed;
use rfc_text::corrections;
use rfc_text::errata::{self, Published};
use rfc_text::reading::Reading;
use units::citations::Citation;
use units::{Role, Tree};
use versions::{DEFAULT_SET, VersionSet, Versions};

use crate::lean::Files;

/// Where the corrections of the texts are, `<text>/<version>/corrections.txt`, from the root of the repository.
const DATA: &str = "subprojects/net/spec-data";

/// Where the library is, from the root of the repository, and where the files go.
const LIBRARY: &str = "subprojects/net/lean/";
const DIRECTORY: &str = "subprojects/net/lean/Net/Gen";

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    match run(&arguments) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(why) => {
            eprintln!("net-gen: {why:#}");
            ExitCode::from(2)
        }
    }
}

/// Run a command at the root of the repository; `false` when it found something wrong.
fn run(arguments: &[String]) -> Result<bool> {
    let is_check = match arguments.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["gen"] => false,
        ["gen", "--check"] => true,
        _ => bail!("the command is `net-gen gen [--check]`"),
    };
    let versions = Versions::load(Path::new("."))?;
    let set = versions.set(DEFAULT_SET)?;
    let texts = Texts::of(&set)?;
    let (files, is_all_noticed) = files(&texts, is_check)?;
    let files = generated::files(files)?;
    if is_check {
        let is_right = generated::is_right(Path::new(DIRECTORY), &files)?;
        return Ok(is_right && is_all_noticed & is_quoted_where_it_stands(&texts)?);
    }
    println!("{DIRECTORY}: {}", generated::write(Path::new(DIRECTORY), &files)?);
    Ok(true)
}

/// All files, and whether every change of what is read is noticed, if that is asked.
fn files(texts: &Texts, is_check: bool) -> Result<(Files, bool)> {
    let mut messages = Vec::new();
    let mut all = Vec::new();
    for source in &tls::SOURCES {
        let (mut text, corrected) = texts.read(source.text).with_context(|| source.text.to_string())?;
        all.push(tls::read(source, &mut text, &corrected).with_context(|| source.text.to_string())?);
        messages.push((text, corrected));
    }
    let (mut files, count) = tls::files(&all, None)?;
    println!("{count}");
    let mut drawings = Vec::new();
    let mut drawn = Vec::new();
    for (name, _) in packets::SOURCES {
        let (mut text, _) = texts.read(name).with_context(|| name.to_string())?;
        drawn.push(packets::read(name, &mut text).with_context(|| name.to_string())?);
        drawings.push(text);
    }
    let packets = packets::files(&drawn, true)?;
    println!("{}", packets::count(&drawn));
    let mut grammars = Vec::new();
    let mut said = Vec::new();
    for source in &grammar::SOURCES {
        let (mut text, _) = texts.read(source.text).with_context(|| source.text.to_string())?;
        said.push(grammar::read(source, &mut text).with_context(|| source.text.to_string())?);
        grammars.push(text);
    }
    let rules = grammar::files(&said, true)?;
    println!("{}", grammar::count(&said));
    let mut listed = Vec::new();
    let mut lists = Vec::new();
    for name in registries::SOURCES {
        let (mut text, _) = texts.read(name).with_context(|| name.to_string())?;
        listed.push(registries::read(name, &mut text).with_context(|| name.to_string())?);
        lists.push(text);
    }
    let registries = registries::files(&listed);
    println!("{}", registries::count(&listed));
    let (mut trace, _) = texts.read(traces::SOURCE).context(traces::SOURCE)?;
    let key = traces::key(&mut trace).context(traces::SOURCE)?;
    let shown = traces::read(&mut trace).context(traces::SOURCE)?;
    println!("{}", traces::count(&key, &shown));
    let shown = vec![traces::module(&key, &shown)];
    let try_all = || -> Result<bool> {
        let mut is_all_noticed = is_noticed(traces::SOURCE, &trace, &shown, |text| {
            let key = traces::key(text)?;
            Ok(vec![traces::module(&key, &traces::read(text)?)])
        });
        for (i, (name, text)) in registries::SOURCES.iter().zip(&lists).enumerate() {
            is_all_noticed &= is_noticed(name, text, &registries, |text| {
                let own = registries::read(name, text)?;
                Ok(registries::files(&with(&listed, i, &own)))
            });
        }
        for (i, (source, (text, corrected))) in tls::SOURCES.iter().zip(&messages).enumerate() {
            is_all_noticed &= is_noticed(source.text, text, &files, |text| {
                let own = tls::read(source, text, corrected)?;
                Ok(tls::files(&with(&all, i, &own), Some(&files))?.0)
            });
        }
        let packets = packets::files(&drawn, false)?;
        for (i, ((name, _), text)) in packets::SOURCES.iter().zip(&drawings).enumerate() {
            is_all_noticed &= is_noticed(name, text, &packets, |text| {
                let own = packets::read(name, text)?;
                packets::files(&with(&drawn, i, &own), false)
            });
        }
        let rules = grammar::files(&said, false)?;
        for (i, (source, text)) in grammar::SOURCES.iter().zip(&grammars).enumerate() {
            is_all_noticed &= is_noticed(source.text, text, &rules, |text| {
                let own = grammar::read(source, text)?;
                grammar::files(&with(&said, i, &own), false)
            });
        }
        Ok(is_all_noticed)
    };
    let is_all_noticed = !is_check || generated::is_tried(try_all)?;
    files.extend(packets);
    files.extend(rules);
    files.extend(registries);
    files.extend(shown);
    files.push(names::module_of(&files)?);
    Ok((files, is_all_noticed))
}

/// What all texts say, with another one in this place.
fn with<'a, T>(all: &'a [T], place: usize, own: &'a T) -> Vec<&'a T> {
    let mut all: Vec<&T> = all.iter().collect();
    all[place] = own;
    all
}

/// Whether every change of what is read of a text gives other files.
fn is_noticed(
    name: &str,
    text: &Reading,
    files: &Files,
    read: impl Fn(&mut Reading) -> Result<Files> + Sync,
) -> bool {
    let (unnoticed, count) = unnoticed(text, files, read);
    unnoticed.iter().for_each(|change| println!("{name} {change}: nobody would notice"));
    println!("{name}: {} of {count} changes of what is read are noticed", count - unnoticed.len());
    unnoticed.is_empty()
}

/// Whether every sentence that the library quotes is in the section that it names, and what the documents quote is in the text that they are
/// about. What is generated has its quotations from there.
fn is_quoted_where_it_stands(all_texts: &Texts) -> Result<bool> {
    let tree = Tree::read(Path::new("."))?;
    let documents = pages::DOCUMENTS.quoted(Path::new("."))?;
    let is_by_hand = |at: &str| at.starts_with(LIBRARY) && !at.starts_with(DIRECTORY);
    let mut all: Vec<(&str, &String, Vec<Citation>)> = Vec::new();
    for (at, quotation, places) in tree.placed.iter().filter(|(at, ..)| is_by_hand(at)) {
        all.push((at, quotation, places.clone()));
    }
    let is_own = |name: &str| Path::new(DATA).join(name).is_dir();
    for page in documents.iter().filter(|page| is_own(&page.text)) {
        let place = Citation::new(&page.text, None);
        all.extend(page.quotations.iter().map(|own| (page.at.as_str(), own, vec![place.clone()])));
    }
    let mut texts: BTreeMap<String, Reading> = BTreeMap::new();
    let (mut count, mut is_all_there) = (0, true);
    for (at, quotation, places) in &all {
        let own: BTreeSet<&str> = places.iter().map(|place| place.text.as_str()).collect();
        for name in own {
            if !texts.contains_key(name) {
                // A draft is cited by all of its name, and pinned without what every one has.
                let input = name.strip_prefix("draft-ietf-").unwrap_or(name);
                let (text, _) = all_texts.read(input).with_context(|| format!("{at} quotes {name}"))?;
                texts.insert(name.to_string(), text);
            }
            count += 1;
            if !texts[name].has(name, quotation, places) {
                println!("{at}: \"{quotation}\" is not in the places that it names of {name}");
                is_all_there = false;
            }
        }
    }
    println!("{count} sentences of {} texts are quoted by the library and the documents", texts.len());
    // Something has to be generated from each section that is read whole.
    for (text, section) in whole::all() {
        let name = if text.starts_with("rfc") { text.to_string() } else { format!("draft-ietf-{text}") };
        let told = tree.told(&name, section).and_then(|told| told.by.get(&Role::Library));
        if !told.is_some_and(|places| places.iter().any(|at| at.starts_with(DIRECTORY))) {
            println!("{text}, {section} is read whole, and nothing is generated from it");
            is_all_there = false;
        }
    }
    Ok(is_all_there)
}

/// The texts of a version set, and the errata of those that have corrections here.
struct Texts<'a> {
    set: &'a VersionSet<'a>,
    errata: BTreeMap<u32, Published>,
}

impl<'a> Texts<'a> {
    fn of(set: &'a VersionSet<'a>) -> Result<Texts<'a>> {
        let mut names = Vec::new();
        for entry in std::fs::read_dir(DATA).with_context(|| format!("reading {DATA}"))? {
            let name = entry?.file_name().into_string().ok().context("a text has a name")?;
            if set.version(&name).is_ok_and(|version| corrections_of(&name, version).is_file()) {
                names.push(name);
            }
        }
        let names: Vec<&str> = names.iter().map(String::as_str).collect();
        Ok(Texts { set, errata: errata::published(&set.directory(errata::INPUT)?, None, &names)? })
    }

    /// A text with its corrections, and what the library says of these: `erratum 2865`, and where the page of one is.
    fn read(&self, name: &str) -> Result<(Reading, Vec<String>)> {
        let file = if name.starts_with("rfc") { format!("{name}.txt") } else { "draft.txt".to_string() };
        let path = self.set.directory(name)?.join(file);
        let text = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
        let path = corrections_of(name, self.set.version(name)?);
        if !path.is_file() {
            return Ok((Reading::new(&text), vec![]));
        }
        let file = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
        let corrections = corrections::parse(&file, name, &self.errata)
            .with_context(|| format!("the corrections in {}", path.display()))?;
        let shown = corrections.iter().map(|one| {
            let erratum = one.erratum.map(|number| format!("erratum {number}"));
            let page = one.page.as_ref().map(|page| format!("`docs/spec-issues/{page}.md`"));
            match (erratum, page) {
                (Some(erratum), Some(page)) => format!("{erratum} ({page})"),
                (erratum, page) => erratum.or(page).unwrap_or_default(),
            }
        });
        Ok((Reading::corrected(&text, &corrections)?, shown.collect()))
    }
}

/// The file with the corrections of a text.
fn corrections_of(name: &str, version: &str) -> PathBuf {
    Path::new(DATA).join(name).join(version).join("corrections.txt")
}
