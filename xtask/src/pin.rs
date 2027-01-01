//! `cargo xtask fetch --pin <address or spec>…`: entries for texts that `external.toml` does not have yet (spec 003 FR7). It finds the
//! newest published version of each, brings it, and writes its entry with its hash and its line in `versions.toml`. The title, the
//! month and the license are read from the text itself; where one of them is not found, nothing is written, and it says so.
//!
//! It knows how the makers of the web's standards publish: W3C's dated pages, WHATWG's review drafts, RFCs, the drafts of the IETF, and
//! the repositories of what is published nowhere else, whose branch `gh-pages` has the pages that people read.

use std::fs;
use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};
use versions::{DEFAULT_SET, Latest, Version, Versions};

use crate::cli::Verdict;
use crate::fetch::{self, Network};
use crate::repo::Repo;
use crate::texts::{self, Listed};
use crate::whole;

/// What pinning a text takes from the network. A test has its own.
pub trait Outside {
    /// A page as text.
    fn page(&self, address: &str) -> Result<String>;
    /// The newest commit of a branch of a repository, or without one of its main branch. None if there is no such branch.
    fn head(&self, repository: &str, branch: Option<&str>) -> Result<Option<String>>;
    /// The day of a commit, `2026-12-28`, and every file that it has.
    fn commit(&self, repository: &str, commit: &str) -> Result<(String, Vec<String>)>;
    /// The last commits of the main branch that changed a file, the newest first, each with its day.
    fn commits(&self, repository: &str, path: &str) -> Result<Vec<(String, String)>>;
    /// Bring a version to a directory and say its hash.
    fn bring(&self, pin: &Version, to: &Path) -> Result<String>;
}

/// The newest version of a text, before it is there.
#[derive(Debug)]
struct Newest {
    /// Its name in `external.toml`.
    name: String,
    latest: Latest,
    /// Without one the text says it.
    version: Option<String>,
    /// What to bring. It has no hash and no license yet.
    pin: Version,
    /// The file that says its title and its license.
    main: String,
    title: Option<String>,
}

/// A text that is pinned now.
#[derive(Debug, PartialEq, Eq)]
struct Pinned {
    name: String,
    version: String,
    entry: String,
    /// What it names as a part of itself and was not brought.
    missing: Vec<String>,
}

/// The line that says who reads a text: `coverage` counts what it has.
const READER: &str = "used-by = [\"coverage\"]";

/// The parts of an address behind `https://`.
fn parts(address: &str) -> Vec<&str> {
    address.split('/').skip(2).filter(|part| !part.is_empty()).collect()
}

/// A name for `external.toml`: `H.222.0` is `h222-0` there, and `wai-aria-1.2` is `wai-aria-1-2`.
fn plain(name: &str) -> String {
    name.to_lowercase().replace('.', "-")
}

fn newest(outside: &dyn Outside, address: &str, list: &[Listed]) -> Result<Newest> {
    ensure!(address.starts_with("https://"), "`{address}` is no address");
    let parts = parts(address);
    let (host, last) = (parts[0], parts[parts.len() - 1]);
    let is_it = |text: &&Listed| text.url.trim_end_matches('/') == address.trim_end_matches('/');
    let listed = list.iter().find(is_it);
    match host {
        "www.rfc-editor.org" => rfc(last),
        "datatracker.ietf.org" => draft(outside, last, listed),
        "www.w3.org" if parts.get(1) == Some(&"TR") => dated_page(outside, last, listed),
        _ if host.ends_with(".spec.whatwg.org") => whatwg(outside, host, listed),
        _ => {
            let listed =
                listed.with_context(|| format!("nothing says how `{address}` publishes its versions"))?;
            of_repository(outside, listed)
        }
    }
}

fn rfc(last: &str) -> Result<Newest> {
    let name = last.trim_end_matches(".txt").to_string();
    let number = name.strip_prefix("rfc").filter(|number| number.parse::<u32>().is_ok());
    ensure!(number.is_some(), "`{last}` is no RFC");
    let (main, mut pin) = (format!("{name}.txt"), Version::default());
    pin.files.insert(main.clone(), format!("https://www.rfc-editor.org/rfc/{name}.txt"));
    let latest = Latest::Fixed { fixed: "an RFC does not change".to_string() };
    Ok(Newest { name, latest, version: None, pin, main, title: None })
}

fn draft(outside: &dyn Outside, last: &str, listed: Option<&Listed>) -> Result<Newest> {
    ensure!(last.starts_with("draft-"), "`{last}` is no draft");
    let page = format!("https://datatracker.ietf.org/doc/{last}/");
    let pattern = format!("{last}-{{version}}");
    let version = fetch::found(&outside.page(&page)?, &pattern)
        .with_context(|| format!("{page} has no version of the draft"))?;
    let (main, mut pin) = ("draft.txt".to_string(), Version::default());
    pin.files.insert(main.clone(), format!("https://www.ietf.org/archive/id/{last}-{version}.txt"));
    let own = ["draft-ietf-", "draft-irtf-", "draft-"].into_iter().find_map(|start| last.strip_prefix(start));
    let name = plain(listed.map_or(own.unwrap_or(last), |text| &text.shortname));
    Ok(Newest {
        name,
        latest: Latest::Page { page, pattern },
        version: Some(version),
        pin,
        main,
        title: None,
    })
}

/// W3C keeps each version of a page at an address with its date, and lists them all in the page's history. They can have other names
/// there than the page has now: Pointer Events 4 is `pointerevents4`, and CSS 2 was `CSS22`.
fn dated_page(outside: &dyn Outside, last: &str, listed: Option<&Listed>) -> Result<Newest> {
    let page = format!("https://www.w3.org/standards/history/{last}/");
    let text = outside.page(&page)?;
    let dated = text.match_indices("/TR/").filter_map(|(at, start)| {
        // `/TR/2026/WD-pointerevents4-20261217/`
        let rest = &text[at + start.len()..];
        let (year, rest) = rest.split_once('/')?;
        let (name, _) = rest.split_once(['/', '"', '<'])?;
        let (short, date) = name.rsplit_once('-')?;
        let (_, short) = short.split_once('-')?;
        let is_a_day = date.len() == 8 && date.chars().all(|c| c.is_ascii_digit()) && date.starts_with(year);
        is_a_day
            .then(|| (date.to_string(), short.to_string(), format!("https://www.w3.org/TR/{year}/{name}/")))
    });
    let newest = dated.max_by_key(|(date, ..)| date.clone());
    let (version, short, address) = newest.with_context(|| format!("{page} has no version"))?;
    let (main, mut pin) = ("spec.html".to_string(), Version::default());
    for other in listed.iter().flat_map(|text| text.other_pages()) {
        pin.files.insert(other.to_string(), format!("{address}{other}"));
    }
    pin.files.insert(main.clone(), address);
    let title = listed.map(|text| text.title.clone());
    let latest = Latest::Page { page, pattern: format!("-{short}-{{version}}/") };
    Ok(Newest { name: plain(last), latest, version: Some(version), pin, main, title })
}

/// WHATWG publishes a review draft of each standard twice a year. A new standard has none yet, and then it is the page at a commit.
fn whatwg(outside: &dyn Outside, host: &str, listed: Option<&Listed>) -> Result<Newest> {
    let name = plain(host.strip_suffix(".spec.whatwg.org").unwrap_or(host));
    let title = listed.map(|text| format!("{} Standard", text.title));
    let (main, mut pin) = ("spec.html".to_string(), Version::default());
    let page = format!("https://{host}/review-drafts/");
    let pattern = "\"{version}/\"".to_string();
    if let Some(version) = outside.page(&page).ok().and_then(|text| fetch::found(&text, &pattern)) {
        pin.files.insert(main.clone(), format!("{page}{version}/"));
        return Ok(Newest {
            name,
            latest: Latest::Page { page, pattern },
            version: Some(version),
            pin,
            main,
            title,
        });
    }
    let source = listed.and_then(Listed::source).with_context(|| format!("{page} has no review draft"))?;
    // The server keeps the page of a commit only when the commit changed it. So it is the last commit whose page is there: what came
    // after that is no change to the text.
    let commits = outside.commits(&source.0, &source.1)?;
    let address = |commit: &str| format!("https://{host}/commit-snapshots/{commit}/");
    let Some((commit, day)) = commits.iter().find(|(commit, _)| outside.page(&address(commit)).is_ok())
    else {
        // Then it is the text's source.
        return of_repository(outside, listed.context("the list has it")?);
    };
    pin.files.insert(main.clone(), address(commit));
    Ok(Newest {
        name,
        latest: Latest::Head { head: source.0, branch: None },
        version: Some(day.clone()),
        pin,
        main,
        title,
    })
}

/// A text that is published from a repository without versions: its page at the newest commit of `gh-pages`, or its source where that
/// branch does not have it.
fn of_repository(outside: &dyn Outside, listed: &Listed) -> Result<Newest> {
    let (repository, source) =
        listed.source().with_context(|| format!("W3C's list has no repository for {}", listed.title))?;
    const PAGES: &str = "gh-pages";
    for (branch, paths) in [(Some(PAGES), listed.published()), (None, vec![source])] {
        let Some(head) = outside.head(&repository, branch)? else { continue };
        let (day, files) = outside.commit(&repository, &head)?;
        let Some(main) = paths.into_iter().find(|path| files.contains(path)) else { continue };
        // Its license, where the repository has it in a file.
        let is_license = |file: &&String| {
            let name = file.to_uppercase();
            !file.contains('/')
                && ["LICENSE", "LICENCE", "COPYING"].iter().any(|start| name.starts_with(start))
        };
        let paths = files.iter().filter(is_license).cloned().chain([main.clone()]).collect();
        let pin = Version { git: Some(repository.clone()), commit: Some(head), paths, ..Version::default() };
        let latest = Latest::Head { head: repository, branch: branch.map(str::to_string) };
        let (name, title) = (plain(&listed.shortname), Some(listed.title.clone()));
        return Ok(Newest { name, latest, version: Some(day), pin, main, title });
    }
    bail!("{repository} has neither the page nor the source of {}", listed.title)
}

/// What a text of the IETF says at its beginning: its month and its title.
fn head_of_rfc(text: &str) -> Option<(String, String)> {
    const MONTHS: [&str; 12] = [
        "January",
        "February",
        "March",
        "April",
        "May",
        "June",
        "July",
        "August",
        "September",
        "October",
        "November",
        "December",
    ];
    let mut blocks: Vec<Vec<&str>> = vec![Vec::new()];
    for line in text.trim_start_matches('\u{feff}').lines() {
        match blocks.last_mut() {
            Some(block) if !line.trim().is_empty() => block.push(line),
            Some(block) if !block.is_empty() => blocks.push(Vec::new()),
            _ => {}
        }
        if blocks.len() > 3 {
            break;
        }
    }
    let [head, title, ..] = &blocks[..] else { return None };
    // The month is the last thing of a line of the head: `Category: Standards Track                  June 2022`.
    let month = head.iter().find_map(|line| {
        let mut words = line.split_whitespace().rev();
        let (year, month) = (words.next()?, words.next()?);
        let month = MONTHS.iter().position(|name| *name == month)? + 1;
        (year.len() == 4 && year.parse::<u32>().is_ok()).then(|| format!("{year}-{month:02}"))
    });
    let words =
        title.iter().flat_map(|line| line.split_whitespace()).filter(|word| !word.starts_with("draft-"));
    Some((month.unwrap_or_default(), words.collect::<Vec<_>>().join(" ")))
}

/// The license of a text, by what it says.
fn license(text: &str) -> Option<&'static str> {
    const TRUST: &str = "BCP 78 and the IETF Trust's Legal Provisions";
    let flat = text.split_whitespace().collect::<Vec<_>>().join(" ");
    // Every one of the words of a rule stands in the text; the first rule that fits holds.
    let rules: [(&[&str], &'static str); 16] = [
        (
            &["Creative Commons Attribution 4.0 International License", "BSD 3-Clause License"],
            "CC-BY-4.0; BSD-3-Clause for portions in source code",
        ),
        (
            &[TRUST, "Revised BSD License"],
            "IETF Trust's Legal Provisions, with Revised BSD for code (its section \"Copyright Notice\")",
        ),
        (
            &[TRUST, "Simplified BSD License"],
            "IETF Trust's Legal Provisions, with Simplified BSD for code (its section \"Copyright Notice\")",
        ),
        (&[TRUST], "IETF Trust's Legal Provisions (its section \"Copyright Notice\")"),
        (
            &["subject to the rights, licenses and restrictions contained in BCP 78"],
            "BCP 78's, which permits copying it and implementing it (\"Full Copyright Statement\")",
        ),
        (
            &["This document and translations of it may be copied and furnished to others"],
            "the Internet Society's, which permits copying it and implementing it (\"Full Copyright Statement\")",
        ),
        (
            &[
                "Permission is granted to copy and distribute this document for any purpose and without charge",
            ],
            "free to copy and distribute with its notice (\"Notices\")",
        ),
        (&["Distribution of this memo is unlimited"], "distribution is unlimited (\"Status of This Memo\")"),
        (&["aomedia.org/license"], "the Alliance for Open Media's (http://aomedia.org/license/)"),
        (
            &["W3C Community Contributor License Agreement (CLA)"],
            "W3C Community Contributor License Agreement",
        ),
        (&["copyright/software-license"], "W3C Software and Document License"),
        (&["copyright-software-and-document"], "W3C Software and Document License"),
        (&["Consortium/Legal/2023/software-license"], "W3C Software and Document License"),
        (&["W3C Software and Document License"], "W3C Software and Document License"),
        (&["Consortium/Legal/copyright-documents"], "W3C Document License"),
        (
            &["All Software contained in this document", "\"BSD License\""],
            "Ecma International's text and software licenses (\"Copyright & Software License\")",
        ),
    ];
    rules
        .into_iter()
        .find(|(says, _)| says.iter().all(|says| flat.contains(says)))
        .map(|(_, license)| license)
}

/// What a page says of whose it is and of what one may do with it, when no license is known by that.
#[derive(Debug, PartialEq, Eq)]
enum Notice {
    None,
    /// Only whose it is, `Copyright © 2015 Khronos Group`: no terms, so that those of its repository hold.
    Bare(String),
    /// Something about its terms, too: nothing else speaks for the page then.
    WithTerms,
}

fn notice(page: &str) -> Notice {
    let tags = page
        .split('<')
        .enumerate()
        .map(|(i, piece)| if i == 0 { piece } else { piece.split_once('>').map_or("", |(_, text)| text) });
    let text = tags
        .collect::<Vec<_>>()
        .join("\n")
        .replace("&copy;", "©")
        .replace("&#169;", "©")
        .replace("&nbsp;", " ");
    let lines = || text.lines().map(str::trim).filter(|line| !line.is_empty());
    let is_about_terms = |line: &str| {
        let line = line.to_lowercase();
        [
            "licens",
            "licenc",
            "all rights reserved",
            "permission",
            "permissive",
            "terms of use",
            "document use",
            "redistribut",
        ]
        .iter()
        .any(|word| line.contains(word))
    };
    let whose = lines().find(|line| {
        line.to_lowercase().contains("copyright")
            && (line.contains('©') || line.to_lowercase().contains("(c)"))
    });
    match whose {
        None => Notice::None,
        Some(whose) if !lines().any(is_about_terms) => {
            Notice::Bare(whose.split_whitespace().collect::<Vec<_>>().join(" "))
        }
        Some(_) => Notice::WithTerms,
    }
}

/// The license that a repository has in a file.
fn license_of_repository(text: &str) -> Option<&'static str> {
    let flat = text.split_whitespace().collect::<Vec<_>>().join(" ");
    let rules: [(&[&str], &'static str); 8] = [
        (&["W3C Software and Document"], "W3C Software and Document License"),
        (&["W3C SOFTWARE AND DOCUMENT"], "W3C Software and Document License"),
        (&["CC0 1.0 Universal"], "CC0-1.0"),
        (&["Attribution 4.0 International"], "CC-BY-4.0"),
        (&["Apache License", "Version 2.0"], "Apache-2.0"),
        (&["Permission is hereby granted, free of charge, to any person obtaining a copy"], "MIT"),
        (&["Redistribution and use in source and binary forms", "Neither the name"], "BSD-3-Clause"),
        (&["Redistribution and use in source and binary forms"], "BSD-2-Clause"),
    ];
    let fits = |says: &[&str]| says.iter().all(|says| flat.contains(says));
    license(text).or_else(|| rules.into_iter().find(|(says, _)| fits(says)).map(|(_, license)| license))
}

/// The title that a page gives itself.
fn title_of_page(text: &str) -> Option<String> {
    let title = text.split_once("<title>")?.1.split_once("</title>")?.0;
    Some(title.split_whitespace().collect::<Vec<_>>().join(" ")).filter(|title| !title.is_empty())
}

/// Bring the newest version of a text to a directory, and write its entry.
fn pin(outside: &dyn Outside, address: &str, list: &[Listed], to: &Path) -> Result<Pinned> {
    let Newest { name, latest, version, mut pin, main, title } = newest(outside, address, list)?;
    let mut beside = pin.paths.clone();
    pin.hash = outside.bring(&pin, to)?;
    // A source that includes others is no text without them, and they can be anywhere in its repository.
    if !pin.paths.is_empty() && !whole::missing(to)?.included.is_empty() {
        fs::remove_dir_all(to).with_context(|| format!("removing {}", to.display()))?;
        fs::create_dir_all(to).with_context(|| format!("creating {}", to.display()))?;
        beside = std::mem::take(&mut pin.paths);
        pin.hash = outside.bring(&pin, to)?;
    }
    let whole::Missing { included, linked } = whole::missing(to)?;
    let missing: Vec<String> = included.into_iter().chain(linked).collect();
    let read = |file: &str| -> Result<String> {
        let path = to.join(file);
        let bytes = fs::read(&path).with_context(|| format!("reading {}", path.display()))?;
        Ok(String::from_utf8_lossy(&bytes).into_owned())
    };
    let text = read(&main)?;
    let (mut version, mut title) = (version, title);
    if main.ends_with(".txt") {
        let (month, says) =
            head_of_rfc(&text).with_context(|| format!("{main} does not begin as a text of the IETF"))?;
        ensure!(version.is_some() || !month.is_empty(), "{main} does not say its month");
        let address = pin.files.values().next().map_or("", String::as_str);
        let last = address.rsplit('/').next().unwrap_or_default().trim_end_matches(".txt");
        title = Some(match name.strip_prefix("rfc").filter(|_| version.is_none()) {
            Some(number) => format!("RFC {number}, {says}"),
            None => format!("{}, {says}", last.rsplit_once('-').map_or(last, |(draft, _)| draft)),
        });
        version = version.or(Some(month));
    }
    // The text says its license. Where it says nothing of whose it is, a file beside it does.
    beside.retain(|path| *path != main);
    let mut found = license(&text).map(str::to_string);
    let whose = match notice(&text) {
        Notice::None => Some(String::new()),
        Notice::Bare(whose) => Some(format!("; the page itself says only \"{whose}\"")),
        Notice::WithTerms => None,
    };
    if let (None, Some(whose)) = (&found, whose) {
        for file in beside {
            let license = license_of_repository(&read(&file)?);
            found = found.or(license.map(|license| format!("{license} ({file}){whose}")));
        }
    }
    pin.license = found.with_context(|| {
        let says = |text: &str| -> Vec<String> {
            let is_about_it =
                |line: &&str| ["licen", "copyright"].iter().any(|word| line.to_lowercase().contains(word));
            let lines = text.lines().filter(is_about_it);
            lines.take(3).map(|line| line.trim().chars().take(160).collect()).collect()
        };
        format!("{name}: its license is not one that is known here; it says: {}", says(&text).join(" | "))
    })?;
    let title =
        title.or_else(|| title_of_page(&text)).with_context(|| format!("{name} does not say its title"))?;
    let version = version.with_context(|| format!("{name} does not say its version"))?;
    let entry = entry(&name, &title, &latest, &version, &pin);
    Ok(Pinned { name, version, entry, missing })
}

/// A string as TOML writes it.
fn quoted(text: &str) -> String {
    toml::Value::String(text.to_string()).to_string()
}

/// The tables of an input: its own, and the one of its version.
fn entry(name: &str, title: &str, latest: &Latest, version: &str, pin: &Version) -> String {
    let latest = match latest {
        Latest::Page { page, pattern } => format!("page = {}, pattern = {}", quoted(page), quoted(pattern)),
        Latest::Tags { tags, pattern } => format!("tags = {}, pattern = {}", quoted(tags), quoted(pattern)),
        Latest::Head { head, branch } => {
            let branch =
                branch.as_ref().map_or(String::new(), |branch| format!(", branch = {}", quoted(branch)));
            format!("head = {}{branch}", quoted(head))
        }
        Latest::Fixed { fixed } => format!("fixed = {}", quoted(fixed)),
    };
    let is_bare = version.chars().all(|c| c.is_ascii_alphanumeric() || c == '-');
    let table = format!("{name}.versions.{}", if is_bare { version.to_string() } else { quoted(version) });
    let mut lines = vec![
        format!("[{name}]"),
        format!("title = {}", quoted(title)),
        READER.to_string(),
        format!("latest = {{ {latest} }}"),
        String::new(),
        format!("[{table}]"),
    ];
    if let (Some(git), Some(commit)) = (&pin.git, &pin.commit) {
        let paths: Vec<String> = pin.paths.iter().map(|path| quoted(path)).collect();
        lines.push(format!("git = {}", quoted(git)));
        lines.push(format!("commit = {}", quoted(commit)));
        if !paths.is_empty() {
            lines.push(format!("paths = [{}]", paths.join(", ")));
        }
    }
    let files: Vec<String> =
        pin.files.iter().map(|(name, address)| format!("{} = {}", quoted(name), quoted(address))).collect();
    if let [file] = &files[..] {
        lines.push(format!("files = {{ {file} }}"));
    }
    lines.push(format!("hash = {}", quoted(&pin.hash)));
    lines.push(format!("license = {}", quoted(&pin.license)));
    if files.len() > 1 {
        // A table of its own comes last: what follows it would be in it.
        lines.push(format!("\n[{table}.files]"));
        lines.extend(files);
    }
    lines.join("\n") + "\n"
}

/// `versions.toml` with one more line at the end of the set that every command uses.
fn with_line(sets: &str, name: &str, version: &str) -> Result<String> {
    let mut lines: Vec<String> = sets.lines().map(str::to_string).collect();
    let start = lines.iter().position(|line| *line == format!("[{DEFAULT_SET}]"));
    let start = start.with_context(|| format!("versions.toml has no `[{DEFAULT_SET}]`"))? + 1;
    let end =
        lines[start..].iter().position(|line| line.starts_with('[')).map_or(lines.len(), |end| start + end);
    // Behind the last line that picks something: a comment before the next table is that table's.
    let is_pick = |line: &String| !line.trim().is_empty() && !line.starts_with('#');
    let last = lines[start..end].iter().rposition(is_pick).map_or(start, |last| start + last + 1);
    lines.insert(last, format!("{name} = {}", quoted(version)));
    Ok(lines.join("\n") + "\n")
}

/// Pin texts by their addresses, or all that specs name and nobody has pinned, by the numbers of the specs. One that cannot be pinned
/// is told, and keeps no other from being pinned.
pub fn pin_all(repo: &Repo, named: &[String]) -> Result<Verdict> {
    ensure!(
        !named.is_empty(),
        "which texts: their addresses, or the numbers of specs whose texts are missing"
    );
    let versions = Versions::load(&repo.root)?;
    let list = texts::list(&versions)?;
    let mut addresses: Vec<String> = Vec::new();
    for name in named {
        let missing = match name.parse::<u16>() {
            Ok(spec) => texts::missing(repo, spec)?,
            Err(_) => vec![name.clone()],
        };
        addresses
            .extend(missing.into_iter().filter(|address| !addresses.contains(address)).collect::<Vec<_>>());
    }
    // What is pinned already, under whatever name.
    addresses.retain(|address| match texts::pinned_as(&versions, &list, address) {
        Some(name) => {
            println!("{address}: pinned already, as {name}");
            false
        }
        None => true,
    });
    // What a run that was stopped has left goes first.
    let work = repo.path("external").join(".pinning");
    if work.exists() {
        fs::remove_dir_all(&work).with_context(|| format!("removing {}", work.display()))?;
    }
    let (mut not, mut not_whole) = (0, 0);
    for address in &addresses {
        let tree = work.join("tree");
        fs::create_dir_all(&tree).with_context(|| format!("creating {}", tree.display()))?;
        let result = pin(&Network { repo, work: work.join("git") }, address, &list, &tree)
            .and_then(|pinned| put(repo, &pinned, &tree).map(|()| pinned));
        fs::remove_dir_all(&work).with_context(|| format!("removing {}", work.display()))?;
        match result {
            Ok(Pinned { name, version, missing, .. }) => {
                println!("{name} {version}: pinned, from {address}");
                // Whether that belongs to it is for people to say, and until then nothing takes the text for whole.
                if !missing.is_empty() {
                    not_whole += 1;
                    println!("{name} {version}: NOT WHOLE: {}", whole::unsaid(&missing));
                }
            }
            Err(why) => {
                not += 1;
                println!("{address}: NOT PINNED: {why:#}");
            }
        }
    }
    println!("fetch --pin: {} texts, {not} of them not pinned, {not_whole} not whole", addresses.len());
    Ok(Verdict::pass_if(not + not_whole == 0))
}

/// Write the entry and the line, and put the version in its place.
fn put(repo: &Repo, pinned: &Pinned, tree: &Path) -> Result<()> {
    let read = |name: &str| fs::read_to_string(repo.path(name)).with_context(|| format!("reading {name}"));
    let old = Versions::load(&repo.root)?;
    ensure!(old.inputs().all(|(name, _)| name != pinned.name), "external.toml has another `{}`", pinned.name);
    let external = format!("{}\n\n{}", read("external.toml")?.trim_end(), pinned.entry);
    let sets = with_line(&read("versions.toml")?, &pinned.name, &pinned.version)?;
    // Both hold together before either is written.
    let new = Versions::parse(&repo.root, &external, &sets)?;
    fetch::put_in_place(tree, &new.own_place(&pinned.name, &pinned.version))?;
    fs::write(repo.path("external.toml"), external).context("writing external.toml")?;
    fs::write(repo.path("versions.toml"), sets).context("writing versions.toml")
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use super::*;

    /// A network that has these pages, repositories and files.
    #[derive(Default)]
    struct Pages {
        pages: BTreeMap<String, String>,
        /// The newest commit of a branch, with its day and its files.
        heads: BTreeMap<(String, String), (String, String, Vec<String>)>,
        /// What every file has.
        text: String,
        /// What the last text that was pinned names and does not have.
        missing: std::cell::RefCell<Vec<String>>,
    }

    impl Outside for Pages {
        fn page(&self, address: &str) -> Result<String> {
            self.pages.get(address).cloned().with_context(|| format!("no {address}"))
        }

        fn head(&self, repository: &str, branch: Option<&str>) -> Result<Option<String>> {
            let key = (repository.to_string(), branch.unwrap_or("main").to_string());
            Ok(self.heads.get(&key).map(|(commit, ..)| commit.clone()))
        }

        fn commit(&self, _: &str, commit: &str) -> Result<(String, Vec<String>)> {
            let (_, day, files) = self.heads.values().find(|(own, ..)| own == commit).context("no commit")?;
            Ok((day.clone(), files.clone()))
        }

        fn commits(&self, repository: &str, _: &str) -> Result<Vec<(String, String)>> {
            let commit = |letter: &str| letter.repeat(40);
            Ok(match self.heads.get(&(repository.to_string(), "main".to_string())) {
                // The newest one has changed something else, and has no page.
                Some((head, day, _)) => vec![(commit("d"), "2026-12-29".into()), (head.clone(), day.clone())],
                None => Vec::new(),
            })
        }

        fn bring(&self, pin: &Version, to: &Path) -> Result<String> {
            // Without paths it is the whole repository.
            let whole = self
                .heads
                .values()
                .find(|(commit, ..)| pin.paths.is_empty() && pin.commit.as_ref() == Some(commit));
            let whole = whole.into_iter().flat_map(|(_, _, files)| files);
            for name in pin.files.keys().chain(&pin.paths).chain(whole) {
                let path = to.join(name);
                fs::create_dir_all(path.parent().unwrap()).unwrap();
                let mit = "Permission is hereby granted, free of charge, to any\n person obtaining a copy";
                fs::write(path, if name.starts_with("LICENSE") { mit } else { &self.text }).unwrap();
            }
            Ok(format!("sha256:{}", "0".repeat(64)))
        }
    }

    fn listed(text: &str) -> Vec<Listed> {
        serde_json::from_str(text).unwrap()
    }

    /// What `external.toml` holds after a text is pinned, and its name and version.
    fn pinned(outside: &Pages, address: &str, list: &[Listed]) -> Result<(Versions, String, String)> {
        static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let number = NEXT.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
        let to = std::env::temp_dir().join(format!("lean-web-pin-{}-{number}", std::process::id()));
        let result = pin(outside, address, list, &to);
        let _ = fs::remove_dir_all(&to);
        let Pinned { name, version, entry, missing } = result?;
        outside.missing.replace(missing);
        let sets = with_line("[latest]\n\n# More.\n[latest.profiles]\n", &name, &version)?;
        Ok((Versions::parse(Path::new("."), &entry, &sets)?, name, version))
    }

    const W3C: &str = "<a href=\"https://www.w3.org/copyright/software-license/\">license</a>";

    /// spec 003 FR7: each maker of standards has its own way to publish, and `fetch --pin` finds the newest version by it: the last
    /// one of W3C's history, WHATWG's last review draft or its newest commit, an RFC, and the newest commit of a repository.
    #[test]
    fn newest_versions_are_pinned() {
        let list = listed(
            r#"[
            {"shortname": "demo-1", "title": "Demo Level 1", "shortTitle": "Demo 1", "url": "https://www.w3.org/TR/demo-1/",
             "standing": "good", "series": {"shortname": "demo", "title": "Demo", "currentSpecification": "demo-1"},
             "release": {"pages": ["https://www.w3.org/TR/demo-1/two.html"]}},
            {"shortname": "new", "title": "New", "shortTitle": "New", "url": "https://new.spec.whatwg.org/", "standing": "good",
             "series": {"shortname": "new", "title": "New", "currentSpecification": "new"},
             "nightly": {"url": "https://new.spec.whatwg.org/", "repository": "https://github.com/whatwg/new",
                         "sourcePath": "index.bs", "filename": "index.html"}},
            {"shortname": "sync", "title": "Sync", "shortTitle": "Sync", "url": "https://wicg.github.io/sync/spec/",
             "standing": "good", "series": {"shortname": "sync", "title": "Sync", "currentSpecification": "sync"},
             "nightly": {"url": "https://wicg.github.io/sync/spec/", "repository": "https://github.com/WICG/sync",
                         "sourcePath": "spec/index.bs", "filename": "index.html"}}
            ]"#,
        );
        let history = "<a href=\"https://www.w3.org/TR/2025/WD-demo-1-20251231/\"> <a href=\"/TR/2026/CRD-demo-1-20260102/\">\
                       <a href=\"https://www.w3.org/TR/demo-1/\"> <a href=\"https://www.w3.org/TR/2024/WD-demo-20241231/\">";
        let commit = "c".repeat(40);
        let head = |files: &[&str]| {
            (commit.clone(), "2026-12-28".to_string(), files.iter().map(|file| file.to_string()).collect())
        };
        let key =
            |repository: &str, branch: &str| (format!("https://github.com/{repository}"), branch.to_string());
        let mut outside = Pages {
            pages: [
                ("https://www.w3.org/standards/history/demo-1/".to_string(), history.to_string()),
                ("https://old.spec.whatwg.org/review-drafts/".into(), "\"2025-12/\" \"2026-06/\"".into()),
                (format!("https://new.spec.whatwg.org/commit-snapshots/{commit}/"), W3C.into()),
            ]
            .into(),
            heads: [
                (key("whatwg/new", "main"), head(&["index.bs"])),
                (key("WICG/sync", "main"), head(&["spec/index.bs", "LICENSE.md"])),
                (key("WICG/sync", "gh-pages"), head(&["spec/index.html", "LICENSE.md", "x/LICENSE"])),
            ]
            .into(),
            text: W3C.to_string(),
            ..Pages::default()
        };
        let latest = |versions: &Versions, name: &str| {
            let set = versions.set("latest").unwrap();
            let (_, _, pin) = set.picks().find(|(own, ..)| *own == name).unwrap();
            pin.clone()
        };

        let (versions, name, version) = pinned(&outside, "https://www.w3.org/TR/demo-1/", &list).unwrap();
        assert_eq!((name.as_str(), version.as_str()), ("demo-1", "20260102"));
        let pin = latest(&versions, "demo-1");
        let address = "https://www.w3.org/TR/2026/CRD-demo-1-20260102/";
        assert_eq!(pin.files["spec.html"], address);
        assert_eq!(pin.files["two.html"], format!("{address}two.html"));

        let (versions, name, version) = pinned(&outside, "https://new.spec.whatwg.org/", &list).unwrap();
        assert_eq!((name.as_str(), version.as_str()), ("new", "2026-12-28"));
        let address = format!("https://new.spec.whatwg.org/commit-snapshots/{commit}/");
        assert_eq!(latest(&versions, "new").files["spec.html"], address);

        // The published page, and its source once the branch with the pages is gone.
        for (branch, path) in [("gh-pages", "spec/index.html"), ("main", "spec/index.bs")] {
            let (versions, _, version) =
                pinned(&outside, "https://wicg.github.io/sync/spec/", &list).unwrap();
            let pin = latest(&versions, "sync");
            assert_eq!(
                (version.as_str(), &pin.paths[..]),
                ("2026-12-28", &["LICENSE.md".into(), path.into()][..])
            );
            // A page says its license, and a source does not.
            let license =
                if branch == "main" { "MIT (LICENSE.md)" } else { "W3C Software and Document License" };
            assert_eq!(pin.license, license);
            outside.text = "<pre class=metadata>".to_string();
            outside.heads.remove(&key("WICG/sync", branch));
        }

        // A standard that the list does not have says its title itself.
        outside.text = format!("<title> Old\n Standard </title>{W3C}");
        let (versions, _, version) = pinned(&outside, "https://old.spec.whatwg.org/", &[]).unwrap();
        assert_eq!(version, "2026-06");
        assert_eq!(versions.inputs().next().unwrap().1.title, "Old Standard");

        // A page that says whose it is and nothing about its terms leaves these to its repository, and one with terms does not.
        outside.heads.insert(key("WICG/sync", "gh-pages"), head(&["spec/index.html", "LICENSE.md"]));
        outside.text = "<p><span>Copyright &copy; 2026 Somebody</span></p>".to_string();
        let (versions, ..) = pinned(&outside, "https://wicg.github.io/sync/spec/", &list).unwrap();
        let license = latest(&versions, "sync").license;
        assert_eq!(license, "MIT (LICENSE.md); the page itself says only \"Copyright © 2026 Somebody\"");
        outside.text = "<p>Copyright &copy; 2026 Somebody. All rights reserved.".to_string();
        let error = pinned(&outside, "https://wicg.github.io/sync/spec/", &list).unwrap_err();
        assert!(format!("{error:#}").contains("it says: <p>Copyright &copy; 2026 Somebody"), "{error:#}");

        // A source that includes others comes with its whole repository. What is not there either is told, and so is a chapter that
        // a page links.
        outside.heads.remove(&key("WICG/sync", "gh-pages"));
        outside.text = "{% include_relative one.bs %}".to_string();
        let files = ["LICENSE.md", "spec/index.bs", "spec/one.bs"];
        for (files, missing) in [(&files[..], &[][..]), (&files[..2], &["spec/one.bs"][..])] {
            outside.heads.insert(key("WICG/sync", "main"), head(files));
            let (versions, ..) = pinned(&outside, "https://wicg.github.io/sync/spec/", &list).unwrap();
            let pin = latest(&versions, "sync");
            assert_eq!((&pin.paths[..], pin.license.as_str()), (&[][..], "MIT (LICENSE.md)"));
            assert_eq!(*outside.missing.borrow(), missing);
        }
        outside.text = format!("<title>Old</title><a href=\"chapter.html\">2</a>{W3C}");
        pinned(&outside, "https://old.spec.whatwg.org/", &[]).unwrap();
        assert_eq!(*outside.missing.borrow(), ["chapter.html"]);

        // Nothing is made up: not a license, not a version, not a maker.
        for (address, text, why) in [
            (
                "https://www.w3.org/TR/demo-1/",
                "All rights reserved, no license.",
                "it says: All rights reserved",
            ),
            ("https://www.w3.org/TR/other/", W3C, "no https://www.w3.org/standards/history/other/"),
            ("https://example.com/other", W3C, "nothing says how"),
            ("https://www.rfc-editor.org/rfc/rfc1.txt", "One\n", "does not begin as a text of the IETF"),
        ] {
            outside.text = text.to_string();
            let error = format!("{:#}", pinned(&outside, address, &list).unwrap_err());
            assert!(error.contains(why), "{error}");
        }
    }

    /// spec 003 FR7: the texts that people have pinned by hand are the test: with each of them as the answer of its server, the same
    /// version comes out, at the same address and with a license.
    #[test]
    fn pins_are_as_people_write_them() {
        let repo = Repo::find().unwrap();
        let versions = Versions::load(&repo.root).unwrap();
        let Ok(list) = texts::list(&versions) else { return };
        let set = versions.set(DEFAULT_SET).unwrap();
        let mut tried = 0;
        for (name, version, pin) in set.own() {
            let input = versions.inputs().find(|(own, _)| *own == name).unwrap().1;
            let main = ["spec.html".to_string(), "draft.txt".to_string(), format!("{name}.txt")];
            let Some(main) = main.iter().find(|main| pin.files.contains_key(*main)) else { continue };
            let Some(directory) = set.if_there(name).unwrap() else { continue };
            let address = pin.files[main].clone();
            let mut outside = Pages {
                text: String::from_utf8_lossy(&fs::read(directory.join(main)).unwrap()).into_owned(),
                ..Pages::default()
            };
            let asked = match &input.latest {
                Latest::Page { page, .. } if address.starts_with("https://www.w3.org/TR/") => {
                    let short = page.trim_end_matches('/').rsplit('/').next().unwrap();
                    outside.pages.insert(page.clone(), format!("<a href=\"{address}\">"));
                    format!("https://www.w3.org/TR/{short}/")
                }
                Latest::Page { page, .. } if page.contains(".spec.whatwg.org/") => {
                    outside.pages.insert(page.clone(), format!("\"{version}/\""));
                    format!("https://{}/", parts(page)[0])
                }
                Latest::Page { page, .. } if page.contains("datatracker") => {
                    let last = page.trim_end_matches('/').rsplit('/').next().unwrap();
                    outside.pages.insert(page.clone(), format!("{last}-{version}"));
                    page.clone()
                }
                Latest::Fixed { .. } if address.contains("rfc-editor") => address.clone(),
                _ => continue,
            };
            let (own, _, version_there) =
                pinned(&outside, &asked, &list).unwrap_or_else(|why| panic!("{name}: {why:#}"));
            let there = own.set("latest").unwrap().picks().next().unwrap().2.clone();
            assert_eq!((version_there.as_str(), there.files.get(main)), (version, Some(&address)), "{name}");
            // The first words say the license; by hand, one can say more.
            let first = |license: &str| license.split([',', '(', ';']).next().unwrap().trim().to_string();
            let by_hand = first(&pin.license);
            assert_eq!(first(&there.license), by_hand, "{name}");
            tried += 1;
        }
        assert!(tried == 0 || tried > 50, "{tried}");
        // A page of a repository that has no terms, as it is: WebGL's.
        if let Some(directory) = set.if_there("webgl2").unwrap() {
            let page = fs::read(directory.join("specs/latest/2.0/index.html")).unwrap();
            let page = String::from_utf8_lossy(&page);
            assert_eq!(
                (license(&page), notice(&page)),
                (None, Notice::Bare("Copyright © 2015 Khronos Group".into()))
            );
        }
    }

    /// spec 003 FR12: a new input gets its line in the set that every command uses, before the comment of what follows.
    #[test]
    fn a_line_is_added_to_the_set() {
        let sets = "# About.\n\n[latest]\na = \"1\"\n\n# The engines' own.\n[latest.profiles]\na = \"2\"\n";
        let added = with_line(sets, "b", "2026-12").unwrap();
        assert_eq!(added, sets.replace("a = \"1\"\n", "a = \"1\"\nb = \"2026-12\"\n"));
        assert_eq!(with_line("[latest]\na = \"1\"\n", "b", "1").unwrap(), "[latest]\na = \"1\"\nb = \"1\"\n");
        assert!(with_line("[other]\n", "b", "1").is_err());
    }
}
