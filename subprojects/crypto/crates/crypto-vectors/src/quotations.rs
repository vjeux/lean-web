//! What the library's comments quote, held to the texts that they name (spec 003 FR14, spec 004 FR25): a quotation that stands in no text would be a sentence that somebody
//! made up, and the Lean below it would do what nobody asks for. A case is a module, `Cms/Signed`, with all that it quotes:
//!
//! - with a place right behind it, `"…" (RFC 5652, 5.4)`, it stands in that section, word for word;
//! - otherwise it stands in one of the texts that its comment names, or that the whole module names where its comment names none.
//!
//! `…` leaves something out, and `[a]s` is another letter in its place. Nothing is asked of the Lean program, since this is about its source.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, ensure};
use conformance::{Asked, Case, Inputs, Over, Suite, Verdict};
use serde_json::{Value, json};
use units::Tree;
use units::citations::{Citation, citations, text_of_a_file};
use units::lean;
use units::numbers::without_lists;
use units::sentences::{Line, quoted_in};

pub struct Quotations;

/// The library, from the root of the repository.
const LIBRARY: &str = "subprojects/crypto/lean/Crypto";

/// The texts that are pages, whose tags are no words, each with its file and with what comments call it.
const PAGES: [(&str, &str, &[&str]); 5] = [
    ("ecma404", "spec.html", &["ECMA-404"]),
    ("webauthn-3", "spec.html", &["Web Authentication"]),
    ("webcrypto-2", "spec.html", &["Web Crypto"]),
    ("webcrypto-modern-algos", "index.html", &["Web Crypto"]),
    ("webcrypto-secure-curves", "index.html", &["Web Crypto"]),
];

/// The RFCs and drafts that the library names, with the list of their errata.
const RFCS: [&str; 106] = [
    "rfc-errata",
    "arcfour-draft",
    "concrete-hybrid-kems",
    "hpke-hpke",
    "hpke-pq",
    "hybrid-kems",
    "rsa-guidance",
    "rfc10007",
    "rfc1320",
    "rfc1321",
    "rfc2104",
    "rfc2268",
    "rfc2315",
    "rfc2409",
    "rfc2631",
    "rfc2985",
    "rfc3161",
    "rfc3211",
    "rfc3217",
    "rfc3279",
    "rfc3370",
    "rfc3394",
    "rfc3526",
    "rfc3565",
    "rfc3713",
    "rfc3986",
    "rfc4055",
    "rfc4346",
    "rfc4518",
    "rfc4648",
    "rfc5035",
    "rfc5116",
    "rfc5208",
    "rfc5246",
    "rfc5280",
    "rfc5297",
    "rfc5480",
    "rfc5639",
    "rfc5649",
    "rfc5652",
    "rfc5756",
    "rfc5758",
    "rfc5794",
    "rfc5816",
    "rfc5869",
    "rfc5891",
    "rfc5911",
    "rfc5912",
    "rfc5915",
    "rfc5940",
    "rfc5958",
    "rfc6211",
    "rfc6229",
    "rfc6655",
    "rfc6818",
    "rfc6960",
    "rfc6979",
    "rfc7253",
    "rfc7292",
    "rfc7468",
    "rfc7515",
    "rfc7517",
    "rfc7518",
    "rfc7519",
    "rfc7638",
    "rfc7693",
    "rfc7748",
    "rfc7914",
    "rfc7919",
    "rfc8017",
    "rfc8018",
    "rfc8032",
    "rfc8037",
    "rfc8188",
    "rfc8230",
    "rfc8291",
    "rfc8410",
    "rfc8439",
    "rfc8452",
    "rfc8812",
    "rfc8813",
    "rfc8949",
    "rfc8998",
    "rfc9052",
    "rfc9053",
    "rfc9106",
    "rfc9110",
    "rfc9180",
    "rfc9295",
    "rfc9421",
    "rfc9525",
    "rfc9549",
    "rfc9598",
    "rfc9608",
    "rfc9618",
    "rfc9654",
    "rfc9846",
    "rfc9861",
    "rfc9864",
    "rfc9879",
    "rfc9881",
    "rfc9909",
    "rfc9919",
    "rfc9925",
    "rfc9935",
    "rfc9964",
];

/// The texts on pages that it names, with what the reader of pages needs. What may not be quoted, as the ITU's, is not among them, so that a quotation of it is refused.
const PDFS: [&str; 31] = [
    "adobe-core14-metrics",
    "adobe-glyph-list",
    "encoding",
    "nist-corrections",
    "blake2",
    "fips180-4",
    "fips186-4",
    "fips186-5",
    "fips197",
    "fips202",
    "fips203",
    "fips204",
    "fips205",
    "pkcs3",
    "ripemd160",
    "sec1",
    "sec2",
    "siphash",
    "sp800-185",
    "sp800-186",
    "sp800-208",
    "sp800-38a",
    "sp800-38b",
    "sp800-38c",
    "sp800-38d",
    "sp800-38e",
    "sp800-38f",
    "sp800-56a",
    "sp800-56b",
    "sp800-56c",
    "sp800-67",
];

/// The HTML without its tags, in which the entities that quotations can have are the signs.
fn without_tags(page: &str) -> String {
    let mut out = String::with_capacity(page.len());
    let mut is_tag = false;
    for c in page.chars() {
        match c {
            '<' => is_tag = true,
            '>' if is_tag => is_tag = false,
            _ if !is_tag => out.push(c),
            _ => {}
        }
    }
    [("&lt;", "<"), ("&gt;", ">"), ("&quot;", "\""), ("&nbsp;", " "), ("&amp;", "&")]
        .iter()
        .fold(out, |own, (from, to)| own.replace(from, to))
}

/// A text, by the names of its sections. What a page has is in one of them without a name.
#[derive(Default)]
struct Text {
    sections: BTreeMap<String, Vec<Line>>,
}

impl Text {
    /// Add what stands in a section: as it is, and without the bars before the lines of what a text changes in another one and without the hyphens of comments in ASN.1, and without the bars of its tables.
    fn add(&mut self, section: &str, words: &str) {
        let bare = |line: &str| {
            let line = line.trim_start();
            let line = line.strip_prefix('|').unwrap_or(line).trim_start();
            line.strip_prefix("--").unwrap_or(line).to_string()
        };
        let without: Vec<String> = words.lines().map(bare).collect();
        let own = self.sections.entry(section.to_string()).or_default();
        own.extend([Line::of(words), Line::of(&without.join("\n")), Line::of(&words.replace('|', " "))]);
    }

    /// Whether it has a quotation, in a section or anywhere.
    fn has(&self, quotation: &str, section: Option<&str>) -> bool {
        let is_one = |name: &String| section.is_none_or(|own| own == name || name.is_empty());
        self.sections
            .iter()
            .filter(|(name, _)| is_one(name))
            .any(|(_, all)| all.iter().any(|own| own.has(quotation)))
    }
}

type Texts = BTreeMap<String, Text>;

impl Suite for Quotations {
    fn name(&self) -> &str {
        "quotations"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let root = inputs.own().join("../../..");
        let mut modules = Vec::new();
        below(&root.join(LIBRARY), &mut modules)?;
        let texts = texts(inputs)?;
        let mut cases = Vec::new();
        for path in modules {
            let name = path.strip_prefix(root.join(LIBRARY))?.with_extension("").display().to_string();
            let part = name.split('/').next().unwrap_or_default();
            // What is generated quotes nothing but what its generator has read, and a test says what it is about.
            if ["Gen", "Test", "Run"].contains(&part) || name.contains("/Gen/") {
                continue;
            }
            let source = std::fs::read_to_string(&path).with_context(|| path.display().to_string())?;
            let (count, wrong) = wrong(&texts, &source);
            cases.push(Case { id: name, request: json!({ "quotations": count }), expected: json!(wrong) });
        }
        ensure!(!cases.is_empty(), "{LIBRARY} has no modules");
        Ok(cases)
    }

    fn judge(&self, case: &Case, _: &Value) -> Verdict {
        match case.expected.as_array().map_or(&[][..], Vec::as_slice) {
            [] => Verdict::pass(),
            all => Verdict::fail(all.iter().filter_map(Value::as_str).collect::<Vec<_>>().join("; ")),
        }
    }

    fn converse(&self, case: &Case, _: &mut Asked<'_>) -> Result<Verdict, Over> {
        Ok(self.judge(case, &Value::Null))
    }
}

/// How many quotations a module has, and those that are not where they say to be. The numbers of sentences at the end of a comment, `[RFC 5652: 5.4/1]`, say which ones somebody has held the Lean to, and name no text for what the comment quotes.
fn wrong(texts: &Texts, source: &str) -> (usize, Vec<String>) {
    let mut comments = lean::split(source).comments;
    comments.iter_mut().for_each(|comment| comment.text = without_lists(&comment.text));
    let about = comments.first().and_then(|comment| text_of_a_file(&comment.text));
    let of_all: BTreeSet<String> =
        comments.iter().flat_map(|comment| citations(&comment.text, about.as_deref()).texts).collect();
    let (mut count, mut wrong) = (0, Vec::new());
    for comment in &comments {
        let named = citations(&comment.text, about.as_deref()).texts;
        let named: BTreeSet<&String> = about.iter().chain(&named).collect();
        let named = if named.is_empty() { of_all.iter().collect() } else { named };
        // A page has no sections here, and a comment names it by its title.
        let line = comment.text.split_whitespace().collect::<Vec<_>>().join(" ");
        let pages = PAGES.iter().filter(|(.., titles)| titles.iter().any(|title| line.contains(title)));
        let pages: Vec<&str> = pages.map(|(name, ..)| *name).collect();
        for (quotation, places) in quoted_in(&comment.text, about.as_deref()) {
            count += 1;
            let is_at = |place: &Citation| {
                texts.get(&place.text).is_some_and(|text| text.has(&quotation, place.section.as_deref()))
            };
            let is_there = if places.is_empty() {
                named.iter().any(|name| texts.get(*name).is_some_and(|text| text.has(&quotation, None)))
            } else {
                places.iter().any(is_at)
            };
            let is_on_a_page =
                || pages.iter().any(|name| texts.get(*name).is_some_and(|text| text.has(&quotation, None)));
            if is_there || is_on_a_page() {
                continue;
            }
            let shown = |place: &Citation| match &place.section {
                Some(section) => format!("{}, {section}", place.text),
                None => place.text.clone(),
            };
            let where_: Vec<String> = match places.is_empty() {
                true => named.iter().map(|name| name.to_string()).collect(),
                false => places.iter().map(shown).collect(),
            };
            let what =
                if where_.is_empty() { "no text that it names".to_string() } else { where_.join(" and ") };
            wrong.push(format!("line {}: \"{quotation}\" is not in {what}", comment.line));
        }
    }
    (count, wrong)
}

/// The modules below a directory.
fn below(folder: &Path, found: &mut Vec<PathBuf>) -> Result<()> {
    let entries = std::fs::read_dir(folder).with_context(|| format!("reading {}", folder.display()))?;
    let mut all = entries.map(|entry| Ok(entry?.path())).collect::<Result<Vec<_>>>()?;
    all.sort();
    for path in all {
        if path.is_dir() {
            below(&path, found)?;
        } else if path.extension().is_some_and(|own| own == "lean") {
            found.push(path);
        }
    }
    Ok(())
}

/// The texts that the library names and whose words may be here, by what comments call them.
fn texts(inputs: &Inputs) -> Result<Texts> {
    let of = |names: &[&str]| -> Result<Vec<(String, PathBuf)>> {
        names.iter().map(|name| Ok((name.to_string(), inputs.directory(name)?.to_path_buf()))).collect()
    };
    let mut found = Texts::new();
    for (cited, rfc) in rfc_text::read(&of(&RFCS)?)? {
        let own = found.entry(cited).or_default();
        for section in &rfc.sections {
            own.add(&section.name, &section.title);
            let paragraphs: Vec<String> = section.paragraphs.iter().map(|one| one.text()).collect();
            own.add(&section.name, &paragraphs.join("\n\n"));
        }
        let front: Vec<String> = rfc.front.iter().map(|one| one.text()).collect();
        own.add("", &front.join("\n\n"));
    }
    for own in pdf_text::coverage(&of(&PDFS)?, &Tree::default())? {
        let text = found.entry(own.cited).or_default();
        for said in &own.units {
            text.add(&said.section, said.passage.text());
        }
    }
    for (name, file, _) in PAGES {
        let page = std::fs::read_to_string(inputs.directory(name)?.join(file))?;
        found.entry(name.to_string()).or_default().add("", &without_tags(&page));
    }
    Ok(found)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn texts() -> Texts {
        let mut own = Text::default();
        own.add("3.1", "A lid closes a box. The box MUST be empty | before that.");
        own.add("3.2", "   | NEW: a lid\n   | is red.");
        own.add("4", "Lid ::= INTEGER -- a number that is\n-- never negative");
        Texts::from([("rfc1".to_string(), own)])
    }

    fn refused(comment: &str) -> usize {
        wrong(&texts(), &format!("/-! # Lids (RFC 1) -/\n\n/-- {comment} -/\ndef lid := 1\n")).1.len()
    }

    /// spec 063 FR6, spec 003 FR14: a quotation stands in the text that its comment names, in the section behind it, word for word; one that somebody made up, or changed, or gave another section, is refused.
    #[test]
    fn what_no_text_has_is_refused() {
        for right in [
            "\"A lid closes a box\" (RFC 1, 3.1)",
            "\"[a] lid closes a box\" (RFC 1, 3.1), and \"The box […] before that\"",
            "\"a lid is red\" (RFC 1, 3.2), and \"never negative\" (RFC 1, 4)",
            "\"a number that is never negative\"",
            "no quotation at all (RFC 1, 9)",
            "\"A lid closes a box\" [RFC 2: 3.1/2, 3]",
            "\"A lid closes a box\". [RFC 2: 3.1/2; erratum 7]",
        ] {
            assert_eq!(refused(right), 0, "{right}");
        }
        for made_up in [
            "\"A lid opens a box\" [RFC 1: 3.1/1]",
            "\"A lid opens a box\" (RFC 1, 3.1)",
            "\"A lid closes the box\"",
            "\"a lid closes a box\" (RFC 1, 3.1)",
            "\"A lid closes a box\" (RFC 1, 3.2)",
            "\"box\" and \"bag\"",
            "\"A lid closes a box\" (RFC 2, 3.1)",
        ] {
            assert_eq!(refused(made_up), 1, "{made_up}");
        }
    }
}
