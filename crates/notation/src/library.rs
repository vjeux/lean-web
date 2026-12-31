//! The texts of the web that the pass reads, all at once (spec 002 FR18, spec 020 FR1): every input of `external.toml` that is a
//! page and that `gen` or `coverage` reads.
//!
//! A text links to the others at the addresses where they are published: `https://drafts.csswg.org/css-values/#length`,
//! `https://www.w3.org/TR/css-values-4/#length`. W3C's list of the web's specifications (the input `browser-specs`) says which
//! addresses are one text, and which texts are the levels of one series. When all pages are read, each link to a text that is pinned
//! gets the name of its definition here, `css-values-4#length`: the text at that address when it has the id, and else the level of
//! the same series that has it.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

use anyhow::{Context, Result, ensure};
use serde_json::Value;
use versions::{Latest, Version, VersionSet, Versions};

use crate::respec::{self, Terms};
use crate::whatwg::{Element, Node, Standard};

/// W3C's list of the web's specifications.
const LIST: &str = "browser-specs";

/// The commands that read a text as this library does.
const READERS: &[&str] = &["gen", "coverage"];

/// Ecma's texts are written with other marks, and have a reader of their own (`spec.rs`).
const ECMA: &[&str] = &["ecma", "tc39-"];

/// The texts that the others call: what they define has a plain name when something else has the same one.
const FIRST: &[&str] = &[
    "infra",
    "webidl",
    "dom",
    "html",
    "fetch",
    "url",
    "encoding",
    "streams",
    "xhr",
    "mimesniff",
    "storage",
    "console",
    "uievents",
    "pointerevents",
    "hr-time",
    "performance-timeline",
    "csp",
    "referrer-policy",
    "service-workers",
    "file-api",
    "css-syntax-3",
    "css-values-4",
    "selectors-4",
    "cssom-1",
    "cssom-view-1",
    "css-cascade-5",
    "geometry",
    "webidl",
];

/// Where links lead that no list has: where a text was before.
const ALSO: &[(&str, &str)] = &[
    ("html.spec.whatwg.org/", "html"),
    ("www.w3.org/TR/html/", "html"),
    ("www.w3.org/TR/html5/", "html"),
    ("w3c.github.io/html/", "html"),
    ("www.w3.org/TR/dom/", "dom"),
    ("www.w3.org/TR/url/", "url"),
    ("www.w3.org/TR/encoding/", "encoding"),
    ("www.w3.org/TR/WebIDL/", "webidl"),
    ("www.w3.org/TR/WebIDL-1/", "webidl"),
    ("heycam.github.io/webidl/", "webidl"),
    ("www.w3.org/TR/CSS2/", "css2"),
    ("www.w3.org/TR/CSS21/", "css2"),
    ("drafts.fxtf.org/geometry/", "geometry"),
    ("w3c.github.io/web-animations/", "web-animations-1"),
    ("w3c.github.io/webappsec/specs/mixedcontent/", "mixed-content"),
    // CSS Scoping has gone into CSS Shadow.
    ("drafts.csswg.org/css-scoping/", "css-shadow-1"),
    ("drafts.csswg.org/css-scoping-1/", "css-shadow-1"),
    ("www.w3.org/TR/css-scoping-1/", "css-shadow-1"),
    ("www.khronos.org/registry/webgl/specs/latest/1.0/", "webgl1"),
    ("www.khronos.org/registry/webgl/specs/latest/2.0/", "webgl2"),
    ("tc39.es/ecma262/", "ecma262"),
    ("tc39.github.io/ecma262/", "ecma262"),
    ("www.w3.org/TR/xpath", "xpath-1"),
    ("www.w3.org/TR/xslt", "xslt-1"),
    ("www.w3.org/TR/css-device-adapt", "css-device-adapt-1"),
    ("w3c.github.io/IndexedDB/", "indexeddb"),
    ("w3c.github.io/long-animation-frames/", "long-animation-frames"),
];

/// A text that is pinned: its name, its version and the files that its pages are in.
pub struct Pinned {
    pub name: String,
    pub title: String,
    pub version: String,
    /// The first page, and then the others.
    pub pages: Vec<PathBuf>,
}

/// The texts of a set, those that the others call in front. Whoever reads their pages asks first whether they are here (`read`): what is
/// generated is made from their transcriptions, and needs none.
pub fn pinned(versions: &Versions, set: &VersionSet) -> Result<Vec<Pinned>> {
    let mut out = Vec::new();
    for (name, version, pin) in set.own() {
        let input = versions.inputs().find(|(own, _)| *own == name).context("a set picks inputs")?.1;
        if ECMA.iter().any(|start| name.starts_with(start))
            || !input.used_by.iter().any(|by| READERS.contains(&by.as_str()))
        {
            continue;
        }
        let mut pages: Vec<PathBuf> = pin
            .files
            .keys()
            .chain(&pin.paths)
            .filter(|name| name.ends_with(".html"))
            .map(PathBuf::from)
            .collect();
        let is_main =
            |page: &PathBuf| page.file_name().is_some_and(|name| name == "spec.html" || name == "index.html");
        // One without such a page has several texts, and the first that is pinned is in front.
        if pages.is_empty() {
            continue;
        }
        let main = pages.iter().position(is_main).unwrap_or(0);
        let directory = versions.directory(name, version);
        pages.iter_mut().for_each(|page| *page = directory.join(&page));
        pages.swap(0, main);
        pages[1..].sort();
        out.push(Pinned {
            name: name.to_string(),
            title: input.title.clone(),
            version: version.to_string(),
            pages,
        });
    }
    let place = |text: &Pinned| FIRST.iter().position(|name| *name == text.name).unwrap_or(FIRST.len());
    out.sort_by_key(|text| (place(text), text.name.clone()));
    Ok(out)
}

/// How many texts are made into trees at once. Each makes millions of small pieces, and more of them only wait for memory: all 427 texts take 0.4 s with 8 to 12, and
/// 1 s with 174.
const PAGES: usize = 12;

/// The texts, read.
pub fn read(versions: &Versions, set: &VersionSet, texts: &[Pinned]) -> Result<Vec<Standard>> {
    for text in texts {
        versions.fetched(&text.name, &text.version)?;
    }
    let mut trees: Vec<Element> =
        at_once(PAGES, texts, |text| tree(&text.pages).with_context(|| format!("in {}", text.name)))
            .into_iter()
            .collect::<Result<_>>()?;
    let ids: HashMap<&str, HashSet<String>> =
        texts.iter().map(|text| text.name.as_str()).zip(in_parallel(&trees, ids_of)).collect();
    let homes = Homes::new(versions, set, texts)?;
    std::thread::scope(|scope| {
        let (homes, ids) = (&homes, &ids);
        for (text, tree) in texts.iter().zip(&mut trees) {
            scope.spawn(move || resolve(tree, &text.name, homes, ids));
        }
    });
    let headed: HashMap<&str, Headed> = texts
        .iter()
        .map(|text| text.name.as_str())
        .zip(in_parallel(&trees, headed))
        .filter(|(_, headed)| !headed.is_empty())
        .collect();
    std::thread::scope(|scope| {
        let headed = &headed;
        for (text, tree) in texts.iter().zip(&mut trees) {
            scope.spawn(move || into_headings(tree, &text.name, headed));
        }
    });
    // The texts that are pinned as sources, whose links lead to the definitions of all.
    let sources: Vec<usize> =
        in_parallel(texts, is_source).into_iter().enumerate().filter_map(|(i, is)| is.then_some(i)).collect();
    if !sources.is_empty() {
        sources.iter().for_each(|&i| respec::name_definitions(&mut trees[i]));
        let mut terms = Terms::default();
        texts.iter().zip(&trees).for_each(|(text, tree)| terms.add(&text.name, tree));
        for i in sources {
            respec::expand(&mut trees[i], &texts[i].name, &terms);
        }
    }
    Ok(each_in_parallel(trees, Standard::of))
}

/// Whether a text is a source that ReSpec would change.
fn is_source(text: &Pinned) -> bool {
    text.pages.first().and_then(|page| text_of(page).ok()).is_some_and(|page| respec::is_source(&page))
}

/// The pages of a text as one tree.
pub fn tree(pages: &[PathBuf]) -> Result<Element> {
    let page = |path: &PathBuf| {
        let mut page =
            crate::whatwg::page(&text_of(path)?).with_context(|| format!("in {}", path.display()))?;
        page.attributes.push((crate::whatwg::PAGE.to_string(), path.display().to_string()));
        anyhow::Ok(page)
    };
    let mut read = pages.iter().map(page).collect::<Result<Vec<Element>>>()?.into_iter();
    let mut out = read.next().context("a text has a page")?;
    // The others after the first, in the order in which its table of contents names them.
    let file =
        |path: &PathBuf| path.file_name().map(|name| name.to_string_lossy().into_owned()).unwrap_or_default();
    let mut order: Vec<String> = Vec::new();
    walk(&out, &mut |element| {
        let link = element.attribute("href").split('#').next().unwrap_or_default();
        if !order.iter().any(|known| known == link) {
            order.push(link.to_string());
        }
    });
    let mut others: Vec<(usize, String, Element)> = pages[1..]
        .iter()
        .map(file)
        .zip(read)
        .map(|(name, page)| {
            (order.iter().position(|known| *known == name).unwrap_or(order.len()), name, page)
        })
        .collect();
    others.sort_by(|a, b| (a.0, &a.1).cmp(&(b.0, &b.1)));
    out.children.extend(others.into_iter().map(|(_, _, page)| Node::Element(page)));
    Ok(out)
}

/// The text of a page. The oldest are in ISO-8859-1, where each byte is the code point with its number.
pub fn text_of(path: &Path) -> Result<String> {
    let bytes = std::fs::read(path).with_context(|| format!("reading {}", path.display()))?;
    match String::from_utf8(bytes) {
        Ok(text) => Ok(text),
        Err(e) => {
            // Browsers read the bytes from 80 to 9F as something else (Encoding Standard §4.2), so a page with one is none of these.
            let bytes = e.into_bytes();
            ensure!(
                !bytes.iter().any(|b| matches!(b, 0x80..=0x9F)),
                "{} is in no encoding that is read here",
                path.display()
            );
            Ok(bytes.into_iter().map(char::from).collect())
        }
    }
}

/// Do something with each element, the outer ones first.
fn walk<'a>(element: &'a Element, f: &mut impl FnMut(&'a Element)) {
    f(element);
    for node in &element.children {
        if let Node::Element(child) = node {
            walk(child, f);
        }
    }
}

fn ids_of(tree: &Element) -> HashSet<String> {
    let mut out = HashSet::new();
    walk(tree, &mut |element| {
        if !element.attribute("id").is_empty() {
            out.insert(element.attribute("id").to_string());
        }
    });
    out
}

/// The headings with an id of their own in which every definition has one too: the ids of these, each with its words.
type Headed = HashMap<String, Vec<(String, String)>>;

fn headed(tree: &Element) -> Headed {
    let mut out = Headed::new();
    walk(tree, &mut |element| {
        let id = element.attribute("id");
        if id.is_empty() || !crate::whatwg::is_heading(element) {
            return;
        }
        let mut found = Vec::new();
        walk(element, &mut |inside| {
            if inside.name == "dfn" {
                found.push((inside.attribute("id").to_string(), words_of(inside)));
            }
        });
        if !found.is_empty() && found.iter().all(|(own, _)| !own.is_empty()) {
            out.insert(id.to_string(), found);
        }
    });
    out
}

/// The words of an element, with one space between them.
fn words_of(element: &Element) -> String {
    fn plain(element: &Element, out: &mut String) {
        for node in &element.children {
            match node {
                Node::Text(text) => *out += &text.words,
                Node::Element(child) => plain(child, out),
            }
        }
    }
    let mut out = String::new();
    plain(element, &mut out);
    out.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// A link that leads to a heading and says the words of a definition in it means that one: “a ⟦`canvas`⟧ element” leads to the section “The
/// ⟦`canvas`⟧ element” (HTML §4.12.5), and what is defined there has an id of its own.
fn into_headings(element: &mut Element, name: &str, headed: &HashMap<&str, Headed>) {
    let link = element.attribute("href");
    if let Some((text, id)) = link.split_once('#')
        && !text.contains("://")
        && let Some(own) = headed.get(if text.is_empty() { name } else { text })
        && let Some(own) = own.get(id)
    {
        let words = words_of(element);
        let mut same = own.iter().filter(|(_, own)| own.eq_ignore_ascii_case(&words));
        if let (Some((id, _)), None) = (same.next(), same.next()) {
            let link = format!("{text}#{id}");
            let own = element.attributes.iter_mut().find(|(name, _)| name == "href");
            own.expect("it has one").1 = link;
        }
    }
    for node in &mut element.children {
        if let Node::Element(child) = node {
            into_headings(child, name, headed);
        }
    }
}

/// Name each link of a text by the definition that it leads to. One in the text itself stays as it is, without the page.
fn resolve(element: &mut Element, name: &str, homes: &Homes, ids: &HashMap<&str, HashSet<String>>) {
    if let Some((_, link)) = element.attributes.iter_mut().find(|(name, _)| name == "href")
        && let Some(target) = homes.target(name, link, ids)
    {
        *link = target;
    }
    for node in &mut element.children {
        if let Node::Element(child) = node {
            resolve(child, name, homes, ids);
        }
    }
}

/// Where the texts are published.
pub struct Homes {
    /// By the start of the address, without `https://`: the texts that are there, the nearest first.
    by_address: BTreeMap<String, Vec<String>>,
}

impl Homes {
    fn new(versions: &Versions, set: &VersionSet, texts: &[Pinned]) -> Result<Homes> {
        let list: Value = serde_json::from_str(&text_of(&set.directory(LIST)?.join("index.json"))?)
            .context("the list of specifications")?;
        let list: Vec<&Value> = list.as_array().context("a list")?.iter().collect();
        let mut of_series: BTreeMap<&str, Vec<(&Value, &str)>> = BTreeMap::new();
        for text in texts {
            let (input, pin) = (
                versions.inputs().find(|(own, _)| *own == text.name).context("it is an input")?.1,
                set.own().find(|(own, ..)| *own == text.name).context("it is picked")?.2,
            );
            if let Some(entry) = entry_of(&list, &text.name, &input.latest, pin) {
                of_series.entry(words(&entry["series"]["shortname"])).or_default().push((entry, &text.name));
            }
        }
        let mut by_address: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for entry in &list {
            let Some(pinned) = of_series.get(words(&entry["series"]["shortname"])) else { continue };
            // The text itself, and then the newest level.
            let level = |entry: &Value| words(&entry["seriesVersion"]).parse::<f64>().unwrap_or(0.0);
            let mut near: Vec<&(&Value, &str)> = pinned.iter().collect();
            near.sort_by(|a, b| {
                let far = |e: &Value| words(&e["shortname"]) != words(&entry["shortname"]);
                far(a.0).cmp(&far(b.0)).then(level(b.0).total_cmp(&level(a.0)))
            });
            let near: Vec<String> = near.into_iter().map(|(_, name)| name.to_string()).collect();
            for address in addresses(entry) {
                by_address.entry(address).or_insert_with(|| near.clone());
            }
        }
        // `www.w3.org/TR/css3-values/`: how the third level of CSS was called.
        for (series, pinned) in &of_series {
            let Some(rest) = series.strip_prefix("css-") else { continue };
            let near: Vec<String> = pinned.iter().map(|(_, name)| name.to_string()).collect();
            by_address.entry(format!("www.w3.org/TR/css3-{rest}/")).or_insert(near);
        }
        // The addresses of a series are those of its current level.
        for entry in &list {
            let current = words(&entry["series"]["currentSpecification"]) == words(&entry["shortname"]);
            let Some(near) = addresses(entry)
                .first()
                .and_then(|address| by_address.get(address))
                .filter(|_| current)
                .cloned()
            else {
                continue;
            };
            for key in ["releaseUrl", "nightlyUrl"] {
                if let Some(address) = plain(words(&entry["series"][key])) {
                    by_address.insert(address, near.clone());
                }
            }
        }
        for (address, name) in ALSO {
            by_address.insert(address.to_string(), vec![name.to_string()]);
        }
        Ok(Homes { by_address })
    }

    /// What a link is about: `#id` when it is in the text itself, `dom#id` when it is in another one that is pinned, and else nothing.
    pub fn target(&self, name: &str, link: &str, ids: &HashMap<&str, HashSet<String>>) -> Option<String> {
        let (address, id) = link.split_once('#')?;
        if address.is_empty() {
            return None;
        }
        let Some((_, address)) = address.split_once("://") else {
            // `painting.html#Fill`: another page of the same text.
            return (!address.contains(['/', ':'])).then(|| format!("#{id}"));
        };
        let id = decoded(id);
        let near = self.near(&decoded(address))?;
        let has = |text: &&String| ids.get(text.as_str()).is_some_and(|ids| ids.contains(&id));
        let text = near.iter().find(has).or(near.first())?;
        Some(if text == name { format!("#{id}") } else { format!("{text}#{id}") })
    }

    /// The texts at an address: those with the longest start of it. A version of a text, and a level that no list has any more, are at
    /// `www.w3.org/TR/2015/CR-compositing-1-20150113/` and `www.w3.org/TR/hr-time-2/`.
    fn near(&self, address: &str) -> Option<&Vec<String>> {
        if let Some(found) = self.at(address) {
            return Some(found);
        }
        let name = address.strip_prefix("www.w3.org/TR/")?.trim_end_matches('/');
        let short = name
            .split_once('/')
            .map_or(name, |(_, version)| short_name(version).unwrap_or(version))
            .split('/')
            .next()?;
        let series = short.trim_end_matches(|c: char| c.is_ascii_digit() || c == '.').trim_end_matches('-');
        [short, series].iter().find_map(|name| self.at(&format!("www.w3.org/TR/{name}/")))
    }

    fn at(&self, address: &str) -> Option<&Vec<String>> {
        let ends = address
            .char_indices()
            .filter(|(_, c)| matches!(c, '/'))
            .map(|(i, _)| i + 1)
            .chain([address.len()]);
        let starts: Vec<&str> = ends.map(|end| &address[..end]).collect();
        starts.iter().rev().find_map(|start| {
            self.by_address.get(*start).or_else(|| self.by_address.get(&format!("{start}/")))
        })
    }
}

/// `pointerevents4` of `WD-pointerevents4-20261217`, as W3C names the versions of a text.
fn short_name(version: &str) -> Option<&str> {
    let (_, rest) = version.split_once('-')?;
    let (name, date) = rest.trim_end_matches('/').rsplit_once('-')?;
    (date.len() == 8 && date.chars().all(|c| c.is_ascii_digit())).then_some(name)
}

/// `%E2%91%A0` in an id is `①`.
fn decoded(id: &str) -> String {
    let mut out = Vec::new();
    let bytes = id.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let code = (bytes[i] == b'%')
            .then(|| id.get(i + 1..i + 3))
            .flatten()
            .and_then(|hex| u8::from_str_radix(hex, 16).ok());
        out.push(code.unwrap_or(bytes[i]));
        i += if code.is_some() { 3 } else { 1 };
    }
    String::from_utf8(out).unwrap_or_else(|_| id.to_string())
}

fn words(value: &Value) -> &str {
    value.as_str().unwrap_or_default()
}

/// An address without how it is fetched and without the name of a page.
fn plain(address: &str) -> Option<String> {
    let (_, rest) = address.split_once("://")?;
    let end = match rest.rsplit_once('/') {
        Some((path, page)) if page.ends_with(".html") => path.len() + 1,
        _ => rest.len(),
    };
    Some(format!("{}/", rest[..end].trim_end_matches('/')))
}

/// The addresses of a text of the list.
fn addresses(entry: &Value) -> Vec<String> {
    let other = entry["nightly"]["alternateUrls"].as_array().map(Vec::as_slice).unwrap_or_default();
    let all = [&entry["url"], &entry["release"]["url"], &entry["nightly"]["url"]].into_iter().chain(other);
    let old = entry["formerNames"].as_array().map(Vec::as_slice).unwrap_or_default();
    // The versions of a proposal are at one address with the text that it is about: `webassembly.github.io/threads/js-api/`.
    all.filter_map(|address| plain(words(address)))
        .chain(old.iter().map(|name| format!("www.w3.org/TR/{}/", words(name))))
        .collect()
}

/// The text of the list that an input is.
fn entry_of<'a>(list: &[&'a Value], name: &str, latest: &Latest, pin: &Version) -> Option<&'a Value> {
    let same = |a: &str, b: &str| a.eq_ignore_ascii_case(b);
    let by_name = |short: &str| {
        let with_level = format!("{short}-1");
        let find = |short: &str| list.iter().copied().find(|entry| same(words(&entry["shortname"]), short));
        find(short).or_else(|| find(&with_level)).or_else(|| {
            let old = |entry: &&Value| {
                entry["formerNames"]
                    .as_array()
                    .is_some_and(|names| names.iter().any(|n| same(words(n), short)))
            };
            list.iter().copied().find(old)
        })
    };
    // `https://www.w3.org/TR/2026/WD-CSP3-20261208/`, and `https://www.w3.org/standards/history/CSP3/` for a page inside one.
    let versions = pin.files.values().filter(|address| address.contains("www.w3.org/TR/"));
    let of_version = versions
        .into_iter()
        .find_map(|address| short_name(address.trim_end_matches('/').rsplit('/').next()?));
    let history = match latest {
        Latest::Page { page, .. } => {
            page.split_once("/standards/history/").map(|(_, short)| short.trim_end_matches('/'))
        }
        _ => None,
    };
    let is_there = |entry: &&Value| {
        let homes = addresses(entry);
        let mine = pin.files.values().filter_map(|address| address.split_once("://")).map(|(_, rest)| rest);
        mine.into_iter().any(|address| {
            homes.iter().any(|home| !home.starts_with("www.w3.org/") && address.starts_with(home.as_str()))
        })
    };
    let in_repository = |entry: &&Value| {
        let Some(git) = &pin.git else { return false };
        let path = words(&entry["nightly"]["sourcePath"]);
        let folder = path.rsplit_once('/').map_or("", |(folder, _)| folder);
        same(words(&entry["nightly"]["repository"]), git)
            && (folder.is_empty()
                || pin.paths.iter().any(|mine| mine.starts_with(folder) || !mine.contains('/')))
    };
    of_version
        .and_then(by_name)
        .or_else(|| history.and_then(by_name))
        .or_else(|| list.iter().copied().find(is_there))
        .or_else(|| by_name(name))
        .or_else(|| list.iter().copied().find(in_repository))
}

/// Check that a text named here is one of the texts.
pub fn known(texts: &[Pinned]) -> Result<()> {
    let names: BTreeSet<&str> = texts.iter().map(|text| text.name.as_str()).collect();
    for name in FIRST {
        ensure!(names.contains(name), "`{name}` is no text of the web that is pinned");
    }
    Ok(())
}

/// The path of a directory with the transcription of a text.
pub fn data(root: &Path, name: &str, version: &str) -> PathBuf {
    root.join("spec-data").join(name).join(version)
}

/// Whether such a directory has a transcription. One with a license only is there because sentences of the text are quoted (spec 003 FR14), one
/// with a phrasebook only because other texts call what this one defines (`[definitions]`), and
/// one with `rules.txt` since they are named by their places (`crates/units`).
pub fn is_transcribed(data: &Path) -> bool {
    let files = std::fs::read_dir(data).into_iter().flatten().flatten();
    let is_beside =
        |name: &std::ffi::OsStr| ["LICENSE.md", "rules.txt", "phrasebook.txt"].iter().any(|own| name == *own);
    files.into_iter().any(|file| !is_beside(&file.file_name()))
}

/// The same for a function that takes the items.
pub fn each_in_parallel<T: Send, R: Send>(items: Vec<T>, f: impl Fn(T) -> R + Sync) -> Vec<R> {
    let items: Vec<Mutex<Option<T>>> = items.into_iter().map(|item| Mutex::new(Some(item))).collect();
    let taken = |item: &Mutex<Option<T>>| item.lock().expect("nobody has failed").take();
    in_parallel(&items, |item| f(taken(item).expect("each is taken once")))
}

/// What a function gives for each item, on all processors.
pub fn in_parallel<T: Sync, R: Send>(items: &[T], f: impl Fn(&T) -> R + Sync) -> Vec<R> {
    at_once(usize::MAX, items, f)
}

/// The same for what takes all processors itself.
pub fn few_at_once<T: Sync, R: Send>(items: &[T], f: impl Fn(&T) -> R + Sync) -> Vec<R> {
    at_once(PAGES, items, f)
}

/// The same with this many at once at most.
fn at_once<T: Sync, R: Send>(most: usize, items: &[T], f: impl Fn(&T) -> R + Sync) -> Vec<R> {
    let n = processors::share().min(items.len().max(1)).min(most);
    // Each thread takes the next one: some texts are a hundred times as long as others.
    let next = AtomicUsize::new(0);
    let mut out: Vec<(usize, R)> = std::thread::scope(|scope| {
        let work = || {
            let mut out = Vec::new();
            while let i = next.fetch_add(1, Ordering::Relaxed)
                && let Some(item) = items.get(i)
            {
                out.push((i, f(item)));
            }
            out
        };
        let threads: Vec<_> = (0..n).map(|_| scope.spawn(work)).collect();
        threads.into_iter().flat_map(|thread| thread.join().expect("no thread ends early")).collect()
    });
    out.sort_by_key(|(i, _)| *i);
    out.into_iter().map(|(_, one)| one).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 020 FR1: a link leads to the definition that is pinned: at any address of its text, in the level that has it, and in
    /// another page of the same text. What is not pinned keeps its address.
    #[test]
    fn links_lead_to_what_is_pinned() {
        let near = |names: &[&str]| names.iter().map(|name| name.to_string()).collect::<Vec<_>>();
        let homes = Homes {
            by_address: [
                ("drafts.csswg.org/css-values/", near(&["css-values-4", "css-values-5"])),
                ("www.w3.org/TR/css-values-5/", near(&["css-values-5", "css-values-4"])),
                ("html.spec.whatwg.org/", near(&["html"])),
                ("www.w3.org/TR/hr-time/", near(&["hr-time"])),
            ]
            .map(|(address, near)| (address.to_string(), near))
            .into(),
        };
        let has = |ids: &[&str]| ids.iter().map(|id| id.to_string()).collect::<HashSet<_>>();
        let ids = HashMap::from([
            ("css-values-4", has(&["length"])),
            ("css-values-5", has(&["length", "random"])),
            ("html", has(&["①"])),
        ]);
        for (link, target) in [
            ("https://drafts.csswg.org/css-values/#length", Some("css-values-4#length")),
            ("https://drafts.csswg.org/css-values/#random", Some("css-values-5#random")),
            ("https://www.w3.org/TR/css-values-5/#length", Some("css-values-5#length")),
            ("https://www.w3.org/TR/css-values-5#length", Some("css-values-5#length")),
            ("https://html.spec.whatwg.org/multipage/parsing.html#%E2%91%A0", Some("html#①")),
            ("https://html.spec.whatwg.org/multipage/parsing.html#gone", Some("html#gone")),
            ("https://www.w3.org/TR/hr-time-2/#now", Some("hr-time#now")),
            ("https://www.w3.org/TR/2015/CR-hr-time-1-20150113/#now", Some("hr-time#now")),
            ("https://www.w3.org/TR/xml/#sec-comments", None),
            ("painting.html#Fill", Some("#Fill")),
            ("#Fill", None),
            ("https://httpwg.org/specs/rfc9110.html#field.accept", None),
        ] {
            assert_eq!(homes.target("svg2", link, &ids).as_deref(), target, "{link}");
        }
        assert_eq!(homes.target("html", "https://html.spec.whatwg.org/#①", &ids).as_deref(), Some("#①"));
    }

    /// spec 004 FR25, spec 003 FR12: a text of which the profiles have another version is one text, and its pages are those of the
    /// set's own version.
    #[test]
    fn a_text_with_two_versions_is_one_text() {
        let hash = "sha256:0123456789012345678901234567890123456789012345678901234567890123";
        let version = |name: &str| {
            format!(
                "[breaks.versions.\"{name}\"]\nfiles = {{ \"spec.html\" = \"https://example.com/{name}/\" }}\nhash = \"{hash}\"\n\
                 license = \"MIT\"\n"
            )
        };
        let external = format!(
            "[breaks]\ntitle = \"Breaks\"\nused-by = [\"coverage\"]\nlatest = {{ page = \"https://example.com/\", pattern = \
             \"version {{version}}\" }}\n{}{}",
            version("1.0"),
            version("2.0")
        );
        let root = std::env::temp_dir().join(format!("lean-web-two-versions-{}", std::process::id()));
        for name in ["1.0", "2.0"] {
            let directory = root.join("external/breaks").join(name);
            std::fs::create_dir_all(&directory).unwrap();
            std::fs::write(versions::stamp_path(&directory), hash).unwrap();
        }
        let sets = "[latest]\nbreaks = \"2.0\"\n[latest.profiles]\nbreaks = \"1.0\"\n";
        let versions = Versions::parse(&root, &external, sets).unwrap();
        let texts = pinned(&versions, &versions.set("latest").unwrap()).unwrap();
        std::fs::remove_dir_all(&root).unwrap();
        let found: Vec<_> = texts.iter().map(|text| (text.version.as_str(), text.pages.as_slice())).collect();
        assert_eq!(found, [("2.0", &[root.join("external/breaks/2.0/spec.html")][..])]);
    }

    /// spec 003 FR14, spec 020 FR1: a text whose sentences are quoted has its license here, and one whose sentences are named by their places
    /// has the file of these. It is not transcribed for that.
    #[test]
    fn a_license_is_no_transcription() {
        let data = std::env::temp_dir().join(format!("lean-web-license-only-{}", std::process::id()));
        assert!(!is_transcribed(&data));
        std::fs::create_dir_all(&data).unwrap();
        std::fs::write(data.join("LICENSE.md"), "Copyright").unwrap();
        std::fs::write(data.join("rules.txt"), "1\tall\t5\t0").unwrap();
        std::fs::write(data.join("phrasebook.txt"), "[definitions]\nrope: operation TheRopeOf(hat)\n")
            .unwrap();
        assert!(!is_transcribed(&data));
        std::fs::write(data.join("ropes.notation"), "").unwrap();
        assert!(is_transcribed(&data));
        std::fs::remove_dir_all(&data).unwrap();
    }

    /// spec 003 FR8, spec 020 FR1: what is generated is made from transcriptions, for which no page has to be here. Whoever reads a page is told
    /// that it is not.
    #[test]
    fn a_text_is_known_without_its_page() {
        let external = "[ropes]\ntitle = \"Ropes\"\nused-by = [\"coverage\"]\nlatest = { page = \"https://example.com/\", pattern = \
             \"version {version}\" }\n[ropes.versions.\"1\"]\nfiles = { \"spec.html\" = \"https://example.com/1/\" }\nhash = \
             \"sha256:0123456789012345678901234567890123456789012345678901234567890123\"\nlicense = \"MIT\"\n";
        let versions = Versions::parse(Path::new("not/here"), external, "[latest]\nropes = \"1\"\n").unwrap();
        let set = versions.set("latest").unwrap();
        let texts = pinned(&versions, &set).unwrap();
        assert_eq!(texts.iter().map(|text| text.name.as_str()).collect::<Vec<_>>(), ["ropes"]);
        let error = read(&versions, &set, &texts).err().expect("it is not here").to_string();
        assert!(error.contains("ropes 1 is not fetched"), "{error}");
    }

    /// spec 020 FR1: a link to a heading means the definition in it whose words the link has, where the definitions there have ids of their own:
    /// “a ⟦`canvas`⟧ element” leads to HTML's section about it. Any other link stays as it is.
    #[test]
    fn a_link_to_a_heading_means_the_definition_that_it_names() {
        let read = |page: &str| crate::whatwg::page(page).expect("the page reads");
        let html = read(
            "<h4 id=the-canvas-element>4.12.5 The <dfn id=canvas><code>canvas</code></dfn> element</h4>\
             <h4 id=the-u-element>4.5.22 The <dfn><code>u</code></dfn> element</h4>\
             <h4 id=both>The <dfn id=thead>thead</dfn> and <dfn id=tbody>tbody</dfn> elements, and <dfn id=t2>tbody</dfn></h4>",
        );
        let headed = HashMap::from([("html", headed(&html))]);
        assert_eq!(headed["html"].len(), 2, "one definition has no id of its own");
        let mut page = read(
            "<p><a href=html#the-canvas-element><code>Canvas</code></a> <a href=html#the-canvas-element>the element</a> \
             <a href=html#the-u-element>u</a> <a href=html#both>thead</a> <a href=html#both>tbody</a> <a href=dom#the-canvas-element>canvas</a>",
        );
        into_headings(&mut page, "dom", &headed);
        let mut links = Vec::new();
        walk(&page, &mut |element| {
            links.extend((element.name == "a").then(|| element.attribute("href").to_string()))
        });
        assert_eq!(
            links,
            [
                "html#canvas",
                "html#the-canvas-element",
                "html#the-u-element",
                "html#thead",
                "html#both",
                "dom#the-canvas-element"
            ]
        );
    }
}
