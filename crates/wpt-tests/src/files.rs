//! Which files are tests, of which kind, and by which addresses (spec 004 FR2). The rules are those of the suite's own manifest, [`tools/manifest/sourcefile.py`][rules] at the pinned commit, whose
//! names the items here have; `wpt-tests manifest` holds what comes of them against the manifest that WPT's tools write.
//!
//! [rules]: https://github.com/web-platform-tests/wpt/blob/66e15b9aa6c1b32b58fcc693237ea83a25262b27/tools/manifest/sourcefile.py

use std::collections::BTreeSet;

use anyhow::{Result, ensure};

use crate::markup::{Syntax, Tag, tags};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Kind {
    Harness,
    Reference,
    Crash,
    Print,
    Manual,
    Visual,
    WebDriver,
    Accessibility,
    Conformance,
    Test262,
}

impl Kind {
    pub const ALL: [Kind; 10] = [
        Kind::Harness,
        Kind::Reference,
        Kind::Crash,
        Kind::Print,
        Kind::Manual,
        Kind::Visual,
        Kind::WebDriver,
        Kind::Accessibility,
        Kind::Conformance,
        Kind::Test262,
    ];

    /// What the manifest calls it.
    pub fn name(self) -> &'static str {
        match self {
            Kind::Harness => "testharness",
            Kind::Reference => "reftest",
            Kind::Crash => "crashtest",
            Kind::Print => "print-reftest",
            Kind::Manual => "manual",
            Kind::Visual => "visual",
            Kind::WebDriver => "wdspec",
            Kind::Accessibility => "aamtest",
            Kind::Conformance => "conformancechecker",
            Kind::Test262 => "test262",
        }
    }
}

/// The tests of a file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Tests {
    pub kind: Kind,
    /// The address of each from the root of the suite, without the first slash: `dom/abort/event.any.worker.html?a`.
    pub addresses: Vec<String>,
    /// `timeout=long`: it may take a minute, and not ten seconds.
    pub is_long: bool,
}

/// The directories that have no tests, whatever their files look like.
const WITHOUT_TESTS: [&str; 3] = ["resources", "support", "tools"];
const WITHOUT_TESTS_BY_PATH: [&str; 4] = ["common/", "css21/archive/", "css/CSS2/archive/", "css/common/"];

/// The flags of CSS's tests that ask for a person.
const FOR_A_PERSON: [&str; 7] = ["animated", "font", "history", "interact", "paged", "speech", "userstyle"];

/// What the name of a file says.
struct Name<'a> {
    path: &'a str,
    directories: Vec<&'a str>,
    /// Without its ending.
    name: &'a str,
    ending: &'a str,
    /// What stands behind the last hyphen: `manual` in `a-manual.https.html`.
    kind: Option<&'a str>,
    /// What stands between dots behind that: `https`.
    flags: Vec<&'a str>,
}

impl<'a> Name<'a> {
    fn of(path: &'a str) -> Name<'a> {
        let mut directories: Vec<&str> = path.split('/').collect();
        let file = directories.pop().unwrap_or_default();
        // A name that begins with a dot has no ending.
        let (name, ending) = match file.rfind('.').filter(|at| *at > 0) {
            Some(at) => file.split_at(at),
            None => (file, ""),
        };
        let (kind, flags) = match name.rsplit_once('-') {
            Some((_, last)) => {
                let mut parts = last.split('.');
                (parts.next(), parts.collect())
            }
            None => (None, name.split('.').skip(1).collect()),
        };
        Name { path, directories, name, ending, kind, flags }
    }

    fn has(&self, flag: &str) -> bool {
        self.flags.contains(&flag)
    }

    fn is_in(&self, directory: &str) -> bool {
        self.directories.contains(&directory)
    }

    /// How its markup is written, when it has some.
    fn syntax(&self) -> Option<Syntax> {
        match self.ending {
            ".html" | ".htm" => Some(Syntax::Html),
            ".xhtml" | ".xht" | ".xml" | ".svg" => Some(Syntax::Xml),
            _ => None,
        }
    }

    fn is_no_test(&self) -> bool {
        let file = self.path.rsplit('/').next().unwrap_or_default();
        self.directories.is_empty()
            || self.path.split('/').any(|part| WITHOUT_TESTS.contains(&part))
            || WITHOUT_TESTS_BY_PATH.iter().any(|path| self.path.starts_with(path))
            || ["MANIFEST", "."].iter().any(|start| file.starts_with(start))
            || ["META.yml", "WEB_FEATURES.yml"].contains(&file)
            || [".headers", ".ini"].iter().any(|end| file.ends_with(end))
    }

    /// Whether it is the picture that others are compared with: `/reference/`, or `ref` between hyphens or underscores.
    fn is_reference(&self) -> bool {
        let is_one = |part: &str| {
            let part = part.strip_prefix("not").unwrap_or(part);
            part.strip_prefix("ref").is_some_and(|rest| rest.bytes().all(|b| b.is_ascii_digit()))
        };
        self.is_in("reference") && self.directories.first() != Some(&"reference")
            || self.name.split(['-', '_']).any(is_one)
    }
}

/// Whether what is in a file can make it a test. The others need nobody to read them.
pub fn may_be_one(path: &str) -> bool {
    let name = Name::of(path);
    !name.is_no_test() && (name.ending == ".js" || name.syntax().is_some())
}

/// The `// META: <name>=<value>` lines at the head of a script.
pub fn metadata(script: &[u8]) -> Result<Vec<(String, String)>> {
    let mut found = Vec::new();
    for line in script.split(|byte| *byte == b'\n') {
        let Some(line) = line.strip_prefix(b"//") else { break };
        let Some(line) = line.trim_ascii_start().strip_prefix(b"META:") else { break };
        let line = line.trim_ascii_start();
        let end = line.iter().position(|b| !b.is_ascii_alphanumeric() && *b != b'_').unwrap_or(line.len());
        let Some(value) = line[end..].strip_prefix(b"=") else { break };
        found.push((String::from_utf8(line[..end].to_vec())?, String::from_utf8(value.to_vec())?));
    }
    Ok(found)
}

/// The value of the first line with a name.
pub fn first<'a>(metadata: &'a [(String, String)], name: &str) -> Option<&'a str> {
    metadata.iter().find(|(own, _)| own == name).map(|(_, value)| value.as_str())
}

/// The scopes that a file of `.any.js` runs in, by what its `global` says. A word that nobody knows says nothing.
pub fn scopes(global: Option<&str>) -> BTreeSet<&'static str> {
    const ALL: [(&str, &[&str]); 15] = [
        ("window", &["window"]),
        ("window-module", &["window-module"]),
        ("serviceworker", &["serviceworker"]),
        ("serviceworker-module", &["serviceworker-module"]),
        ("sharedworker", &["sharedworker"]),
        ("sharedworker-module", &["sharedworker-module"]),
        ("dedicatedworker", &["dedicatedworker"]),
        ("dedicatedworker-module", &["dedicatedworker-module"]),
        ("worker", &["dedicatedworker", "sharedworker", "serviceworker"]),
        ("worker-module", &["worker-module"]),
        ("shadowrealm-in-window", &["shadowrealm-in-window"]),
        ("shadowrealm-in-shadowrealm", &["shadowrealm-in-shadowrealm"]),
        ("shadowrealm-in-dedicatedworker", &["shadowrealm-in-dedicatedworker"]),
        ("shadowrealm-in-sharedworker", &["shadowrealm-in-sharedworker"]),
        ("jsshell", &["jsshell"]),
    ];
    const SHADOW_REALMS: [&str; 6] = [
        "shadowrealm-in-window",
        "shadowrealm-in-shadowrealm",
        "shadowrealm-in-dedicatedworker",
        "shadowrealm-in-sharedworker",
        "shadowrealm-in-serviceworker",
        "shadowrealm-in-audioworklet",
    ];
    let Some(global) = global.filter(|global| !global.is_empty()) else {
        return BTreeSet::from(["window", "dedicatedworker"]);
    };
    let of = |word: &str| -> Vec<&'static str> {
        if word == "shadowrealm" {
            return SHADOW_REALMS.to_vec();
        }
        let known = ALL.iter().find(|(own, _)| *own == word).map(|(_, scopes)| scopes.to_vec());
        known
            .or_else(|| SHADOW_REALMS.iter().find(|own| **own == word).map(|own| vec![*own]))
            .unwrap_or_default()
    };
    global.split(',').flat_map(|word| of(word.trim())).collect()
}

/// How the address of an `.any.js` file ends in a scope.
fn ending_in(scope: &str) -> String {
    match scope {
        "window" => ".any.html".to_string(),
        "dedicatedworker" => ".any.worker.html".to_string(),
        "dedicatedworker-module" => ".any.worker-module.html".to_string(),
        "shadowrealm-in-serviceworker" | "shadowrealm-in-audioworklet" => format!(".https.any.{scope}.html"),
        "jsshell" => ".any.js".to_string(),
        _ => format!(".any.{scope}.html"),
    }
}

/// The address of an `.any.js` file in a scope. One that has to be loaded over `https` says so once.
fn address_in(path: &str, scope: &str) -> String {
    let ending = ending_in(scope);
    let path = path.replace(".any.", ".");
    let path = if ending.starts_with(".https.") { path.replace(".https.", ".") } else { path };
    format!("{}{ending}", path.strip_suffix(".js").unwrap_or(&path))
}

/// The variants that a file names, and the empty one when it names none.
fn variants(named: Vec<String>) -> Result<Vec<String>> {
    for variant in &named {
        let is_right = variant.is_empty()
            || variant.len() > 1 && variant.starts_with(['?', '#']) && !variant.starts_with("?#");
        ensure!(is_right, "`{variant}` is no variant: it begins with ? or # and says something");
    }
    Ok(if named.is_empty() { vec![String::new()] } else { named })
}

/// The tests of a file, by its path from the root and what is in it; nothing for one that is none.
pub fn tests(path: &str, content: &[u8]) -> Result<Option<Tests>> {
    let name = Name::of(path);
    let alone = |kind| Ok(Some(Tests { kind, addresses: vec![path.to_string()], is_long: false }));
    if name.is_no_test() {
        return Ok(None);
    }
    if name.kind == Some("manual") {
        return alone(Kind::Manual);
    }
    if name.directories[0] == "conformance-checkers" {
        return match name.kind {
            Some("is-valid" | "no-valid") => alone(Kind::Conformance),
            _ => Ok(None),
        };
    }
    if name.ending == ".py" && !["__init__", "conftest"].contains(&name.name) {
        let is_of_driver =
            name.directories[0] == "webdriver" || path.starts_with("infrastructure/webdriver/");
        return match (is_of_driver, name.is_in("aamtests")) {
            (true, _) => alone(Kind::WebDriver),
            (_, true) => alone(Kind::Accessibility),
            _ => Ok(None),
        };
    }
    if name.kind == Some("visual") {
        return alone(Kind::Visual);
    }
    if name.syntax().is_some() && (name.kind == Some("crash") || name.is_in("crashtests")) {
        return alone(Kind::Crash);
    }
    if let Some(syntax) = name.syntax().filter(|_| name.kind == Some("print") || name.is_in("print")) {
        let is_long = is_long(&tags(&text_of(content), syntax));
        return Ok(Some(Tests { kind: Kind::Print, addresses: vec![path.to_string()], is_long }));
    }
    if name.ending == ".js" {
        return of_a_script(&name, content);
    }
    let Some(syntax) = name.syntax() else { return Ok(None) };
    of_markup(&name, &tags(&text_of(content), syntax))
}

/// The text of a document for who looks for its tags: what they are written with is the same in every encoding but two.
fn text_of(content: &[u8]) -> String {
    let wide = |of: fn([u8; 2]) -> u16| {
        let units = content[2..].as_chunks().0.iter().map(|two| of(*two));
        char::decode_utf16(units).map(|c| c.unwrap_or('\u{FFFD}')).collect()
    };
    match content {
        [0xFE, 0xFF, ..] => wide(u16::from_be_bytes),
        [0xFF, 0xFE, ..] => wide(u16::from_le_bytes),
        _ => String::from_utf8_lossy(content).into_owned(),
    }
}

fn of_a_script(name: &Name<'_>, content: &[u8]) -> Result<Option<Tests>> {
    let own = ["any", "worker", "window", "extension"].into_iter().find(|flag| name.has(flag));
    let Some(own) = own else {
        let is_of_test262 = name.is_in("test262");
        return Ok(is_of_test262.then(|| Tests {
            kind: Kind::Test262,
            addresses: vec![name.path.to_string()],
            is_long: false,
        }));
    };
    let metadata = metadata(content)?;
    let addresses: Vec<String> = match own {
        "any" => {
            scopes(first(&metadata, "global")).iter().map(|scope| address_in(name.path, scope)).collect()
        }
        _ => vec![format!("{}.html", name.path.strip_suffix(".js").unwrap_or(name.path))],
    };
    let named = metadata.iter().filter(|(name, _)| name == "variant").map(|(_, value)| value.clone());
    let variants = variants(named.collect())?;
    let with =
        |address: &String| variants.iter().map(|variant| format!("{address}{variant}")).collect::<Vec<_>>();
    Ok(Some(Tests {
        kind: Kind::Harness,
        addresses: addresses.iter().flat_map(with).collect(),
        is_long: metadata.iter().any(|(name, value)| name == "timeout" && value == "long"),
    }))
}

/// Whether a page says that it needs more time than others.
fn is_long(tags: &[Tag]) -> bool {
    let first = tags.iter().find(|tag| tag.is("meta") && tag.attribute("name") == Some("timeout"));
    first.and_then(|tag| tag.attribute("content")).is_some_and(|content| content.eq_ignore_ascii_case("long"))
}

fn of_markup(name: &Name<'_>, tags: &[Tag]) -> Result<Option<Tests>> {
    let all = |element: &str, key: &str, value: &str| -> Vec<&Tag> {
        let is_one = |tag: &&Tag| tag.is(element) && tag.attribute(key) == Some(value);
        tags.iter().filter(is_one).collect()
    };
    let content = |tag: &Tag| tag.attribute("content").unwrap_or_default().to_string();
    let is_for_a_person = || {
        let flags: Vec<String> = all("meta", "name", "flags").into_iter().map(content).collect();
        flags.iter().flat_map(|flags| flags.split_ascii_whitespace()).any(|flag| FOR_A_PERSON.contains(&flag))
    };
    let has_reference = || {
        let links = all("link", "rel", "match").into_iter().chain(all("link", "rel", "mismatch"));
        links.into_iter().any(|link| link.attribute("href").is_some())
    };
    let of = |kind, addresses| Ok(Some(Tests { kind, addresses, is_long: is_long(tags) }));
    let in_variants = || -> Result<Vec<String>> {
        let named = all("meta", "name", "variant").into_iter().filter_map(|tag| tag.attribute("content"));
        let all = variants(named.map(str::to_string).collect())?;
        Ok(all.iter().map(|variant| format!("{}{variant}", name.path)).collect())
    };
    let itself = || vec![name.path.to_string()];
    if !name.is_reference() && is_for_a_person() {
        return of(Kind::Manual, itself());
    }
    if !all("script", "src", "/resources/testharness.js").is_empty() {
        return of(Kind::Harness, in_variants()?);
    }
    if has_reference() {
        return of(Kind::Reference, in_variants()?);
    }
    if !name.is_reference() && all("link", "rel", "help").iter().any(|link| link.attribute("href").is_some())
    {
        return of(Kind::Visual, itself());
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn of(path: &str, content: &str) -> Option<(Kind, Vec<String>, bool)> {
        tests(path, content.as_bytes()).unwrap().map(|own| (own.kind, own.addresses, own.is_long))
    }

    fn one(kind: Kind, address: &str) -> Option<(Kind, Vec<String>, bool)> {
        Some((kind, vec![address.to_string()], false))
    }

    const HARNESS: &str = "<script src='/resources/testharness.js'></script>";

    /// spec 004 FR2: the kind of a test follows from its name first, and then from what its markup says.
    #[test]
    fn wpt_kinds_of_tests() {
        for (path, content, kind) in [
            ("dom/a.html", HARNESS, Some(Kind::Harness)),
            ("dom/a-manual.https.html", HARNESS, Some(Kind::Manual)),
            ("dom/a-visual.html", HARNESS, Some(Kind::Visual)),
            ("dom/a-crash.html", "", Some(Kind::Crash)),
            ("dom/crashtests/a.svg", "", Some(Kind::Crash)),
            ("css/a-print.html", "", Some(Kind::Print)),
            ("css/a.html", "<link rel=match href=b.html>", Some(Kind::Reference)),
            ("css/a.html", "<link rel=mismatch href=b.html>", Some(Kind::Reference)),
            ("css/a.html", "<link rel=match>", None),
            (
                "css/a.html",
                "<link rel=help href=x><meta name=flags content='dom interact'>",
                Some(Kind::Manual),
            ),
            ("css/a.html", "<link rel=help href=x>", Some(Kind::Visual)),
            ("css/a-ref.html", "<link rel=help href=x><meta name=flags content=interact>", None),
            ("css/reference/a.html", "<link rel=help href=x>", None),
            ("css/a-notref12_b.html", "<link rel=help href=x>", None),
            ("css/a-refs.html", "<link rel=help href=x>", Some(Kind::Visual)),
            ("dom/resources/a.html", HARNESS, None),
            ("common/a.html", HARNESS, None),
            ("dom/common/a.html", HARNESS, Some(Kind::Harness)),
            ("a.html", HARNESS, None),
            ("dom/a.html.headers", "", None),
            ("webdriver/tests/a.py", "", Some(Kind::WebDriver)),
            ("dom/aamtests/a.py", "", Some(Kind::Accessibility)),
            ("dom/a.py", "", None),
            ("third_party/test262/test/a.js", "", Some(Kind::Test262)),
            ("dom/a.js", "", None),
            (
                "dom/a.svg",
                "<svg xmlns='http://www.w3.org/2000/svg'><script src='/resources/testharness.js'/></svg>",
                None,
            ),
            (
                "dom/a.svg",
                "<svg xmlns:h='http://www.w3.org/1999/xhtml'><h:script src='/resources/testharness.js'/></svg>",
                Some(Kind::Harness),
            ),
        ] {
            assert_eq!(of(path, content).map(|(kind, ..)| kind), kind, "{path}: {content}");
        }
    }

    /// spec 004 FR2: a script runs in each scope that its first lines name, and each of its variants is a run of its own.
    #[test]
    fn wpt_metadata_is_read() {
        let run = |path: &str, content: &str| of(path, content).unwrap().1;
        assert_eq!(run("a/b.any.js", ""), ["a/b.any.worker.html", "a/b.any.html"]);
        let text = "// META: global=window, worker,nothing\n//META: title=x\n// META: timeout=long\n// META: variant=?a\n// META: variant=?b\n// META: script=x\n";
        let (_, addresses, is_long) = of("a/b.https.any.js", text).unwrap();
        assert!(is_long);
        let all = [".any.worker.html", ".any.serviceworker.html", ".any.sharedworker.html", ".any.html"];
        let expected =
            all.iter().flat_map(|end| ["?a", "?b"].map(|variant| format!("a/b.https{end}{variant}")));
        assert_eq!(addresses, expected.collect::<Vec<_>>());
        // Only the lines at the head say something.
        assert_eq!(run("a/b.any.js", "\n// META: global=window"), ["a/b.any.worker.html", "a/b.any.html"]);
        assert_eq!(run("a/b.any.js", "// META: global=\n"), ["a/b.any.worker.html", "a/b.any.html"]);
        assert_eq!(
            run("a/b.any.js", "// META: global=shadowrealm-in-serviceworker,jsshell"),
            ["a/b.any.js", "a/b.https.any.shadowrealm-in-serviceworker.html"]
        );
        assert_eq!(run("a/b.window.js", ""), ["a/b.window.html"]);
        assert_eq!(run("a/b.worker.js", "// META: variant=#x"), ["a/b.worker.html#x"]);
        assert!(tests("a/b.worker.js", b"// META: variant=x").is_err());
        let markup = format!(
            "<meta name=timeout content=LONG><meta name=variant content='?x=1&amp;y'><meta name=variant content=''>{HARNESS}"
        );
        assert_eq!(
            of("a/b.html", &markup),
            Some((Kind::Harness, vec!["a/b.html?x=1&y".into(), "a/b.html".into()], true))
        );
        assert_eq!(of("a/b.html", HARNESS), one(Kind::Harness, "a/b.html"));
    }
}
