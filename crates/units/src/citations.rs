//! Which places of which texts a comment names: `RFC 8032, 5.1.7`, `RFC 1951 §3.2.2`, `RFC 8017, 3.1 and 3.2`,
//! `FIPS 203, 4.2.1`, `sections 4 and 5 of RFC 4648`, `erratum 5930`.
//!
//! A section without a text, `(5.1.3)` or `§3.2`, is one of the text that the same comment names last before it. In a comment
//! that has named none, it is one of the text that the file's first comment names, if that is about one text only. What a
//! quotation names is cited by the text that it is from, and not by the comment.
//!
//! What a text gives a number besides its sections is cited by its name: `FIPS 203, Algorithm 9`, `Algorithms 13 to 15`, and for
//! what its publisher corrects, `FIPS 186-5, correction 2`.
//!
//! A sentence of a text whose words may not be here is named by its place among those of its section that say what must or should be:
//! `X.690, 8.1.3.5, rule 3`, `X.690, 8.1.3.5, rules 1 to 3 and 5` (`rules`). This cites only these. Who has written down all of a section
//! says `X.690, 8.1.3.5, with rules 1 to 6`. Behind several sections nobody could say which of them a rule is of, and it is of none. A rule
//! that stands in another way, `rule 3 of X.690, 8.1.3.5`, is one that goes astray: the comment would cite all of the section.
//!
//! A citation says that what the comment is about transcribes the section. One that is only mentioned stands behind `see`:
//! `TLS asks for the same (see RFC 9846, 4.3.3)`, up to the end of the parenthesis or the sentence.

use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Citation {
    /// The name that a text has in `external.toml`: `rfc8032`, `fips186-5`, `sp800-38d`, `sec1`, `x690`. A draft has its own,
    /// without its version: `draft-ietf-tls-mldsa`.
    pub text: String,
    /// `5.1.7`, `A.2`; none where the text is named as a whole.
    pub section: Option<String>,
    /// Those of its rules that are named behind it, and then nothing else of it is meant. A few texts have numbers of their own for what they
    /// call so.
    pub rules: Vec<usize>,
}

impl Citation {
    pub fn new(text: &str, section: Option<String>) -> Citation {
        Citation { text: text.to_string(), section, rules: vec![] }
    }
}

/// What a comment cites.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Cited {
    pub places: Vec<Citation>,
    /// The texts that it names, also behind `see`.
    pub texts: BTreeSet<String>,
    /// The numbers of errata.
    pub errata: BTreeSet<u32>,
    /// How many words it has besides.
    pub words: usize,
    /// What it calls a rule with a number, `rule 3`, where no section stands before it that it could be of.
    pub stray: Vec<String>,
    /// How many sections it names of texts that have no name here: `(HTML §8.1.4.6)`, or `(§5.3.4)` in a file that is about none.
    pub of_others: usize,
    /// How many of the places came without a text and are of the last one that was named, or of the one that the file is about.
    pub alone: usize,
}

/// What `comment` cites, where `of` is the text of a section that comes without one.
pub fn citations(comment: &str, of: Option<&str>) -> Cited {
    let mut cited = Cited::default();
    let mut of = of.map(str::to_string);
    let line = without_quotations(&comment.split_whitespace().collect::<Vec<_>>().join(" "));
    let mut cursor = Cursor { line: &line, at: 0, is_ours: true };
    let mut is_only_named = false;
    // Where the last name of a text ends: `T.81's §A.1.1` is of that one.
    let mut behind = 0;
    while cursor.at < line.len() {
        if cursor.is_start_of_word()
            && let Some(rule) = cursor.stray_rule()
        {
            cited.stray.push(rule);
        }
        is_only_named &= !(cursor.rest().starts_with([')', ';']) || cursor.rest().starts_with(". "));
        if !cursor.is_start_of_word() {
            cursor.step();
            continue;
        }
        if cursor.eat_word(&["see ", "cf. "]) {
            is_only_named = true;
            continue;
        }
        let first = cited.places.len();
        if let Some(text) = cursor.text() {
            behind = cursor.at;
            let sections = cursor.sections_of_a_text();
            let whole = sections.is_empty().then_some(None);
            let places = sections.into_iter().map(Some).chain(whole);
            cited.places.extend(places.map(|section| Citation::new(&text, section)));
            of = Some(text);
        } else if let Some((text, sections)) = cursor.sections_before_a_text() {
            cited.places.extend(sections.into_iter().map(|section| Citation::new(&text, Some(section))));
            of = Some(text);
        } else if let Some(errata) = cursor.errata() {
            cited.errata.extend(errata);
        } else if let Some(parts) = cursor.parts() {
            let Some(text) = &of else { continue };
            cited.alone += parts.len();
            cited.places.extend(parts.into_iter().map(|part| Citation::new(text, Some(part))));
        } else if cursor.is_behind_another_name(behind) {
            // The next ones without a text are of that one, too.
            cursor.step();
            cited.of_others += 1;
            of = None;
        } else if let Some(sections) = cursor.sections_alone() {
            let Some(text) = &of else {
                cited.of_others += 1;
                continue;
            };
            cited.alone += sections.len();
            cited.places.extend(sections.into_iter().map(|section| Citation::new(text, Some(section))));
        } else {
            cited.words += usize::from(cursor.rest().starts_with(char::is_alphabetic));
            cursor.step();
        }
        cited.texts.extend(cited.places[first..].iter().map(|place| place.text.clone()));
        // `X.690, 8.1.3.4, rule 1, and 10.1, rule 1`
        let mut is_one = cited.places.len() == first + 1;
        while let Some(place) = cited.places.pop_if(|place| is_one && place.section.is_some()) {
            let is_whole = cursor.has_rules() && (cursor.eat(", with") || cursor.eat(" with"));
            let rules = cursor.rules();
            let next = if rules.is_empty() { None } else { cursor.next_section() };
            is_one = next.is_some();
            let next = next.map(|section| Citation::new(&place.text, Some(section)));
            if is_whole {
                cited.places.push(place.clone());
            }
            cited.places.push(Citation { rules, ..place });
            cited.places.extend(next);
        }
        if is_only_named {
            cited.places.truncate(first);
        }
    }
    cited
}

/// What the labels of a text stand for, by its list of references: `HTTP` is `rfc9110` in one and `rfc2616` in another. One that
/// is no text with a name here is there with `None`.
pub type Labels = BTreeMap<String, Option<String>>;

/// What a text refers to, itself the one named `own`: `Section 5.1.3`, `Section 4.2 of RFC 5280`, `[RFC8017], Section 7.1`,
/// `Section 3 of the RTP profile [X]`, and `[X]` as a whole. In a text, unlike in a comment, a section without a text is always
/// one of its own. Of a text that has no name here, the reference stays as it stands: `[X]`.
pub fn references(prose: &str, own: &str, labels: &Labels) -> Vec<Citation> {
    let line = prose.split_whitespace().collect::<Vec<_>>().join(" ");
    let mut cursor = Cursor { line: &line, at: 0, is_ours: false };
    let mut found = Vec::new();
    let mut add = |text: &str, sections: Vec<String>| {
        let place = |section| Citation::new(text, section);
        let whole = sections.is_empty().then(|| place(None));
        found.extend(sections.into_iter().map(|section| place(Some(section))).chain(whole));
    };
    while cursor.at < line.len() {
        let start = cursor.at;
        if cursor.rest().starts_with('[') && !line[..start].ends_with(char::is_alphanumeric) {
            // `[RFC1034 Section 4.3.4]` has the section in the label.
            if let Some(label) = cursor.label() {
                let (name, inside) = of_a_label(label);
                let is_known =
                    labels.contains_key(name) || text_of_a_label(name, labels) != format!("[{name}]");
                let after = cursor.sections_after();
                let sections = if inside.is_empty() { after } else { inside };
                if is_known || !sections.is_empty() {
                    add(&text_of_a_label(name, labels), sections);
                }
                continue;
            }
        }
        if !cursor.is_start_of_word() {
            cursor.step();
            continue;
        }
        if let Some(text) = cursor.text() {
            add(&text, cursor.sections_after());
        } else if cursor.sign() {
            let sections = cursor.list(true);
            if !sections.is_empty() {
                let text = cursor.text_after(labels).unwrap_or_else(|| own.to_string());
                add(&text, sections);
            }
        }
        if cursor.at == start {
            cursor.step();
        }
    }
    found
}

/// The text that an entry of a list of references is about, by the form of its label, by what stands outside of the title, or by
/// the title: `[SHS] NIST, "Secure Hash Standard", FIPS PUB 180-4`.
pub fn text_of_an_entry(label: &str, entry: &str) -> Option<String> {
    let own = text_of_a_label(label, &Labels::new());
    if !own.starts_with('[') {
        return Some(own);
    }
    let line = entry.split_whitespace().collect::<Vec<_>>().join(" ");
    first_text(&without_quotations(&line)).or_else(|| of_nist(&line)).or_else(|| first_text(&line))
}

/// The first text that a line names.
fn first_text(line: &str) -> Option<String> {
    let mut cursor = Cursor { line, at: 0, is_ours: false };
    while cursor.at < line.len() {
        if cursor.is_start_of_word()
            && let Some(text) = cursor.text()
        {
            return Some(text);
        }
        cursor.step();
    }
    None
}

/// The text of a digital object identifier of NIST's: `10.6028/NIST.FIPS.186-5`, `10.6028/NIST.SP.800-38D`.
fn of_nist(line: &str) -> Option<String> {
    let line = line.to_lowercase();
    ["nist.fips.", "nist.sp."].iter().find_map(|sign| {
        let rest = &line[line.find(sign)? + sign.len()..];
        let end = rest.find(|c: char| !c.is_ascii_alphanumeric() && c != '-').unwrap_or(rest.len());
        let number = rest[..end].trim_end_matches('-');
        let series = sign.trim_start_matches("nist.").trim_end_matches('.');
        (!number.is_empty()).then(|| format!("{series}{number}"))
    })
}

/// The name in a label, and the sections that are there too: `RFC1034 Section 4.3.4`, `RFC5280, Section 4.2`.
fn of_a_label(label: &str) -> (&str, Vec<String>) {
    let lower = label.to_ascii_lowercase();
    let sign = [" section", " appendix", " §"].iter().filter_map(|sign| lower.find(sign)).min();
    let Some(at) = sign else { return (label, vec![]) };
    let mut cursor = Cursor { line: label, at: at + 1, is_ours: false };
    let sections = if cursor.sign() { cursor.list(true) } else { vec![] };
    if sections.is_empty() { (label, vec![]) } else { (label[..at].trim_end_matches(','), sections) }
}

/// The text that a label stands for, by the list or by its own form: `RFC8446`, `RFC-8446`. Else the label as it stands.
fn text_of_a_label(label: &str, labels: &Labels) -> String {
    let number = label.strip_prefix("RFC").map(|rest| rest.trim_start_matches(['-', ' ']));
    let number = number.filter(|number| !number.is_empty() && number.bytes().all(|b| b.is_ascii_digit()));
    if let Some(number) = number {
        return format!("rfc{}", number.trim_start_matches('0'));
    }
    labels.get(label).cloned().flatten().unwrap_or_else(|| format!("[{label}]"))
}

/// The line with nothing between `"…"` and `“…”`. A mark without a second one opens nothing.
fn without_quotations(line: &str) -> String {
    let mut out = String::with_capacity(line.len());
    let mut rest = line;
    while let Some(open) = rest.find(['"', '“']) {
        let mark = if rest[open..].starts_with('"') { '"' } else { '“' };
        let close = if mark == '"' { '"' } else { '”' };
        let inside = open + mark.len_utf8();
        out += &rest[..inside];
        let Some(length) = rest[inside..].find(close) else {
            return out + &rest[inside..];
        };
        out.push(close);
        rest = &rest[inside + length + close.len_utf8()..];
    }
    out + rest
}

/// The one text that a file is about: what its first comment names, if it names no second one.
pub fn text_of_a_file(first: &str) -> Option<String> {
    let texts = citations(first, None).texts;
    texts.into_iter().next().filter(|text| {
        // The set has more than one when any other name is in the comment.
        citations(first, None).places.iter().all(|place| place.text == *text)
    })
}

/// A position in a line whose words have one space between them.
struct Cursor<'a> {
    line: &'a str,
    at: usize,
    /// Whether it is a comment of ours, in which `10.3.2/16` is one sentence of that section (`marks::Sentence`), and not all that it says.
    is_ours: bool,
}

impl<'a> Cursor<'a> {
    fn rest(&self) -> &str {
        &self.line[self.at..]
    }

    fn step(&mut self) {
        self.at += self.rest().chars().next().map_or(1, char::len_utf8);
    }

    /// Whether what is here is not in the middle of a word or a number.
    fn is_start_of_word(&self) -> bool {
        let before = self.line[..self.at].chars().next_back();
        !before.is_some_and(|c| c.is_alphanumeric() || matches!(c, '.' | '-' | '_'))
            || self.rest().starts_with('§')
    }

    fn eat(&mut self, what: &str) -> bool {
        let is_here = self.rest().starts_with(what);
        self.at += if is_here { what.len() } else { 0 };
        is_here
    }

    /// The first of these that is here, whatever the size of its first letter.
    fn eat_word(&mut self, words: &[&str]) -> bool {
        let found = words.iter().find(|word| {
            let mut here = self.rest().chars();
            let mut wanted = word.chars();
            let first = wanted.next().zip(here.next());
            first.is_some_and(|(a, b)| a == b.to_ascii_lowercase())
                && here.as_str().starts_with(wanted.as_str())
        });
        self.at += found.map_or(0, |word| word.len());
        found.is_some()
    }

    /// Digits that no letter follows.
    fn number(&mut self) -> Option<&str> {
        let len = self.rest().bytes().take_while(u8::is_ascii_digit).count();
        if len == 0 || self.rest()[len..].starts_with(char::is_alphanumeric) {
            return None;
        }
        self.at += len;
        Some(&self.line[self.at - len..self.at])
    }

    /// The name of a text: that of its input.
    fn text(&mut self) -> Option<String> {
        let start = self.at;
        let found = self.text_here();
        if found.is_none() {
            self.at = start;
        }
        found
    }

    fn text_here(&mut self) -> Option<String> {
        // Old texts write `RFC-1034`.
        if self.eat("RFC ") || self.eat("RFC-") || self.eat("RFC") {
            return Some(format!("rfc{}", self.number()?.trim_start_matches('0')));
        }
        if self.rest().starts_with("draft-") {
            let is_of_name = |c: &char| c.is_ascii_lowercase() || c.is_ascii_digit() || *c == '-';
            let len = self.rest().chars().take_while(is_of_name).count();
            let name = self.rest()[..len].trim_end_matches('-').to_string();
            self.at += name.len();
            self.eat("`");
            return Some(without_version(&name).to_string());
        }
        if self.eat("FIPS ") {
            let _ = self.eat("PUB ") || self.eat("Pub ") || self.eat("Publication ");
            let name = format!("fips{}", self.number()?);
            let start = self.at;
            let part = self.eat("-").then(|| self.number().map(str::to_string)).flatten();
            if part.is_none() {
                self.at = start;
            }
            return Some(part.map_or(name.clone(), |part| format!("{name}-{part}")));
        }
        if self.eat("SP 800-") || self.eat("Special Publication 800-") {
            let digits = self.rest().bytes().take_while(u8::is_ascii_digit).count();
            let letters = self.rest()[digits..].bytes().take_while(u8::is_ascii_uppercase).count();
            let end = self.at + digits + letters;
            if digits == 0 || letters > 2 || self.line[end..].starts_with(char::is_alphanumeric) {
                return None;
            }
            let name = format!("sp800-{}", self.line[self.at..end].to_lowercase());
            self.at = end;
            // `SP 800-38A-Add`, the addendum on ciphertext stealing.
            return Some(if self.eat("-Add") { format!("{name}-add") } else { name });
        }
        for (prefix, name) in [("SEC ", "sec"), ("ECMA-", "ecma")] {
            if self.eat(prefix) {
                let name = format!("{name}{}", self.number()?);
                // Its first version has curves that the second one has not.
                return Some(if self.eat(" version 1.0") { format!("{name}-1.0") } else { name });
            }
        }
        // Texts whose number says nothing of their name here, and papers.
        const NAMES: [(&str, &str); 27] = [
            // Adobe's Technical Notes, and its manual.
            ("#5176", "cff-5176"),
            ("#5177", "cff-5177"),
            ("[PLRM]", "postscript"),
            ("Khronos Data Format Specification", "khronos-data-format"),
            ("OpenGL ES 2.0", "opengl-es-2.0"),
            ("OpenGL ES 3.0", "opengl-es-3.0"),
            ("GLSL ES 1.00", "glsl-es-1.00"),
            ("GLSL ES 3.00", "glsl-es-3.00"),
            // Its third edition, and not the name of the format.
            ("PNG 3", "png"),
            ("GB/T 32918.1", "sm2-1"),
            ("GB/T 32918.2", "sm2-2"),
            ("GB/T 32918.3", "sm2-3"),
            ("GB/T 32918.4", "sm2-4"),
            ("GB/T 32918.5", "sm2-5"),
            ("GB/T 32905", "sm3"),
            ("GB/T 32907", "sm4"),
            ("PKCS #3", "pkcs3"),
            ("EN 319 122-1", "etsi-en-319122-1"),
            ("WAP-261-WTLS", "wtls"),
            ("[MS-NLMP]", "ms-nlmp"),
            ("[BLAKE2]", "blake2"),
            ("[SipHash]", "siphash"),
            ("[RIPEMD-160]", "ripemd160"),
            ("[XXHASH]", "xxhash"),
            ("ICC.1:2022", "icc"),
            ("ICC.1:2001-04", "icc-v2"),
            // The manual of the compiler of the time zone database, and behind it that of `tzset`.
            ("zic(8)", "zic"),
        ];
        // `PNG 30` is another one than `PNG 3`.
        let is_here = |own: &str| {
            self.rest().strip_prefix(own).is_some_and(|rest| !rest.starts_with(|c: char| c.is_ascii_digit()))
        };
        if let Some((own, name)) = NAMES.iter().find(|(own, _)| is_here(own)) {
            self.at += own.len();
            return Some(name.to_string());
        }
        // The ITU's, which have two digits at least, but for the old ones on fax: `X.690`, `T.81`, `G.723.1`, `T.4`.
        const LETTERS: [char; 8] = ['E', 'G', 'H', 'I', 'Q', 'T', 'V', 'X'];
        let letter = self.rest().chars().next().filter(|c| LETTERS.contains(c))?;
        self.at += 1;
        if !self.eat(".") {
            return None;
        }
        // `E.10` and `I.12` can be sections of appendices, and `G.4` is one. No text here has an appendix T.
        let shortest = match letter {
            'E' | 'I' => 3,
            'T' => 1,
            _ => 2,
        };
        let mut name = letter.to_ascii_lowercase().to_string();
        name += self.number().filter(|number| number.len() >= shortest)?;
        let start = self.at;
        if self.eat(".") {
            match self.number() {
                Some(part) => name += &format!(".{part}"),
                None => self.at = start,
            }
        }
        Some(name)
    }

    /// `5.1.7`, `A.2`, or one number or letter, for which `is_whole` tells whether it is a section.
    fn section(&mut self, may_be_letter: bool) -> Option<String> {
        // `X.690` is a text, and looks like a section of an appendix.
        let start = self.at;
        let is_text = self.text().is_some();
        self.at = start;
        if is_text {
            return None;
        }
        let bytes = self.rest().as_bytes();
        let mut len = match bytes.first()? {
            b'0'..=b'9' => bytes.iter().take_while(|b| b.is_ascii_digit()).count(),
            b'A'..=b'Z' => 1,
            _ => return None,
        };
        let is_letter = bytes[0].is_ascii_uppercase();
        let first = len;
        while bytes.get(len) == Some(&b'.') && bytes.get(len + 1).is_some_and(u8::is_ascii_digit) {
            len += 1 + bytes[len + 1..].iter().take_while(|b| b.is_ascii_digit()).count();
        }
        let behind = &self.rest()[len..];
        let is_sentence = self.is_ours
            && behind.strip_prefix('/').is_some_and(|rest| rest.starts_with(|c: char| c.is_ascii_digit()));
        if behind.starts_with(|c: char| c.is_alphanumeric())
            || is_sentence
            || is_letter && len == first && !may_be_letter
        {
            return None;
        }
        self.at += len;
        Some(self.line[self.at - len..self.at].to_string())
    }

    /// Whether nothing goes on after a number, so that it is a section and no quantity: `RFC 2104, 2: …`, and not
    /// `RFC 2104, 2 bytes`.
    fn is_closed(&self) -> bool {
        let rest = self.rest();
        let ends =
            |rest: &str| rest.is_empty() || rest.starts_with([',', '.', ':', ';', ')', ']', '’', '\'']);
        ends(rest)
            || rest == " -/"
            || [" and ", " or ", " to ", " (", " -/"].iter().any(|word| rest.starts_with(word))
    }

    /// `section `, `sections `, `appendix ` and the like, or `§`: what follows is a section even if it is one number.
    fn sign(&mut self) -> bool {
        const WORDS: [&str; 8] = [
            "sections ",
            "section ",
            "appendices ",
            "appendix ",
            "annexes ",
            "annex ",
            "clauses ",
            "clause ",
        ];
        self.eat("§§ ") || self.eat("§§") || self.eat("§ ") || self.eat("§") || self.eat_word(&WORDS)
    }

    /// `, 5.1 and 5.2`, ` §3.2`, `, sections 4 and 5`, after the name of a text.
    fn sections_of_a_text(&mut self) -> Vec<String> {
        let start = self.at;
        let is_after_comma = self.eat(", ")
            || self.eat(" (")
            || self.eat(" ") && self.rest().starts_with(['§', 's', 'a', 'S', 'A']);
        if is_after_comma && let Some(parts) = self.parts() {
            return parts;
        }
        let is_signed = self.sign();
        if !is_after_comma {
            self.at = start;
            return vec![];
        }
        let found = self.list(is_signed);
        if found.is_empty() {
            self.at = start;
            // The only one, without a letter: `RFC 2104, appendix`.
            if self.eat(", appendix") && self.is_closed() {
                return vec!["appendix".into()];
            }
            self.at = start;
        }
        found
    }

    /// `X` of `[X]`, where one bracket is in no other.
    fn label(&mut self) -> Option<&'a str> {
        const LONGEST: usize = 60;
        let line = self.line;
        let inside = line[self.at..].strip_prefix('[')?;
        let len = inside.find(['[', ']']).filter(|len| (1..LONGEST).contains(len))?;
        if !inside[len..].starts_with(']') {
            return None;
        }
        let from = self.at + 1;
        self.at = from + len + 1;
        Some(&line[from..from + len])
    }

    /// The sections that stand behind the name of a text: `, Section 7.1`, ` (Appendix B)`, `, see Sections 3 and 4`.
    fn sections_after(&mut self) -> Vec<String> {
        let start = self.at;
        // `H.263 (2000) Appendix I`
        let year = self.rest().strip_prefix(" (").and_then(|rest| rest.split_once(')')).map(|(year, _)| year);
        if year.is_some_and(|year| year.len() == 4 && year.bytes().all(|b| b.is_ascii_digit())) {
            self.at += " (2000)".len();
        }
        let _ = self.eat(", ") || self.eat(" (") || self.eat(" ") || self.eat("/");
        let _ = self.eat("in ") || self.eat("see ");
        let first = self.at;
        let sections = if self.sign() { self.list(true) } else { vec![] };
        if sections.is_empty() {
            self.at = start;
            return sections;
        }
        // `[X], Section 7.1, and Section 4.2 of [Y]`: the last ones are of the text behind them.
        let read = &self.line[first..self.at];
        let last = [" Section", " section", " Appendix", " appendix"]
            .iter()
            .filter_map(|sign| read.rfind(sign))
            .max();
        if let Some(last) = last.filter(|_| self.rest().starts_with(" of ")) {
            let mut before = Cursor { line: &self.line[..first + last], at: first, is_ours: self.is_ours };
            let sections = if before.sign() { before.list(true) } else { vec![] };
            self.at = first + last;
            return sections;
        }
        sections
    }

    /// The text that stands behind sections, if it is another one: ` of [X]`, ` of RFC 5280`, ` of the RTP profile [X]`, and
    /// ` of the RTP specification`, which stays as it stands.
    fn text_after(&mut self, labels: &Labels) -> Option<String> {
        const OWN: [&str; 3] = ["this ", "these ", "the present "];
        const TEXTS: [&str; 7] =
            ["specification", "document", "standard", "recommendation", "memo", "profile", "protocol"];
        // `Appendix B.2.1. of [RFC8017]`
        let start = self.at;
        let _ = self.eat(".");
        // `Annex A to G.723.1`, but `Section 3 to compute`.
        if self.eat(" to ") {
            let text = self.text_of_the_itu();
            if text.is_none() {
                self.at = start;
            }
            return text;
        }
        let is_of = self.eat(" of ");
        if !is_of && !self.eat(" in ") && !self.eat(" from ") {
            self.at = start;
            return None;
        }
        let from = self.at;
        if let Some(text) = self.text_of_the_itu() {
            return Some(text);
        }
        if OWN.iter().any(|word| self.rest().starts_with(word)) {
            self.at = start;
            return None;
        }
        let is_text = |word: &str| {
            TEXTS.contains(&word.trim_end_matches(['.', ',', ';', ':', ')']).to_lowercase().as_str())
        };
        // The words up to a label, or to the end of what they say.
        let mut words = 0;
        while words < if is_of { 10 } else { 4 } {
            let here = self.at;
            if let Some(label) = self.label() {
                // `in the template document [X]`, but `in the case when [X] says`.
                let is_of_a_text = is_of || words == 0 || self.line[from..here].split(' ').any(is_text);
                if is_of_a_text {
                    return Some(text_of_a_label(of_a_label(label).0, labels));
                }
                break;
            }
            let word = self.rest().split(' ').next().unwrap_or_default();
            let is_last = word.is_empty() || word.ends_with([',', '.', ';', ':', ')']);
            if is_last || ["and", "or", "|", "section", "Section"].contains(&word) {
                break;
            }
            self.at += word.len();
            self.eat(" ");
            words += 1;
        }
        self.at = start;
        // ` in the case when` is about no text, and ` of the RTP specification` is.
        let named: Vec<&str> = self.line[from..].split(' ').take(4).collect();
        let ends = |word: &str| word.ends_with(['.', ',', ';', ':', ')']);
        let last = named.iter().position(|word| ends(word) || is_text(word)).unwrap_or(named.len() - 1);
        let is_other = is_of && (is_text(named[last]) || named[0].starts_with(char::is_uppercase));
        let name = named[..=last].join(" ");
        is_other.then(|| format!("[{}]", name.trim_end_matches(['.', ',', ';', ':', ')'])))
    }

    /// The name of a text, also behind the words that the ITU's have before them: `ITU-T Recommendation G.729`.
    fn text_of_the_itu(&mut self) -> Option<String> {
        let start = self.at;
        let _ = self.eat("ITU-T ");
        let _ = self.eat("Recommendation ") || self.eat("recommendation ") || self.eat("Rec. ");
        let found = self.text();
        if found.is_none() {
            self.at = start;
        }
        found
    }

    /// `section 5 of RFC 4648`.
    fn sections_before_a_text(&mut self) -> Option<(String, Vec<String>)> {
        let start = self.at;
        let found = (|| {
            if !self.sign() {
                return None;
            }
            let sections = self.list(true);
            (!sections.is_empty() && self.eat(" of ")).then_some(())?;
            Some((self.text()?, sections))
        })();
        if found.is_none() {
            self.at = start;
        }
        found
    }

    /// Whether a section is here that stands behind the name of a text which has none here: `CSS Color 4 §2`, `(Infra §8)`. A word that only begins a sentence is no name, `In §3.2`.
    fn is_behind_another_name(&self, from: usize) -> bool {
        const BEGIN: [&str; 42] = [
            "A", "After", "All", "Also", "An", "And", "Any", "As", "At", "Before", "Both", "But", "By",
            "Each", "For", "From", "How", "If", "In", "It", "Its", "Like", "Of", "On", "Only", "Or", "See",
            "So", "Steps", "Table", "That", "The", "These", "They", "This", "Those", "To", "Under", "Unlike",
            "What", "Where", "With",
        ];
        if !self.rest().starts_with('§') {
            return false;
        }
        let Some(before) = self.line[from..self.at].strip_suffix(' ') else { return false };
        let is_number = |word: &str| !word.is_empty() && word.chars().all(|c| c.is_ascii_digit() || c == '.');
        let mut words = before.split(' ').rev().skip_while(|word| is_number(word));
        let name = words.next().unwrap_or_default().trim_start_matches(['(', '[', '“', '"', '`', '*']);
        name.starts_with(char::is_uppercase)
            && name.ends_with(char::is_alphanumeric)
            && !BEGIN.contains(&name)
    }

    /// `(5.1.3)`, `(5.1.7, step 2)`, `§3.2`, `appendix A`.
    fn sections_alone(&mut self) -> Option<Vec<String>> {
        let start = self.at;
        if self.sign() {
            let found = self.list(true);
            if !found.is_empty() {
                return Some(found);
            }
        } else if self.eat("(") {
            let is_after_space = start == 0 || self.line[..start].ends_with(' ');
            let found = self.list(false);
            let is_dotted = found.iter().all(|section| section.contains('.'));
            if is_after_space
                && !found.is_empty()
                && is_dotted
                && self.rest().starts_with([')', ',', ';', ':'])
            {
                return Some(found);
            }
        }
        self.at = start;
        None
    }

    /// Sections with `, `, ` and `, ` or ` or ` to ` between them.
    fn list(&mut self, is_signed: bool) -> Vec<String> {
        let mut found: Vec<String> = Vec::new();
        loop {
            let start = self.at;
            let mut is_range = false;
            if !found.is_empty() {
                is_range = self.eat(" to ") || self.eat("–");
                let is_joined = is_range || self.eat(", and ") || self.eat(" and ") || self.eat(" or ");
                // After a comma, a number by itself can be anything.
                let is_listed = !is_joined && self.eat(", ");
                if !is_joined && !is_listed {
                    return found;
                }
                let is_signed = self.sign();
                let has_one_number = |rest: &str| {
                    let end = rest.find(|c: char| !c.is_ascii_digit()).unwrap_or(rest.len());
                    !rest[end..].starts_with('.')
                        || !rest[end..].chars().nth(1).is_some_and(|c| c.is_ascii_digit())
                };
                if is_listed
                    && !is_signed
                    && has_one_number(self.rest())
                    && !self.rest().starts_with(char::is_uppercase)
                {
                    self.at = start;
                    return found;
                }
            }
            let Some(section) = self.section(is_signed) else {
                self.at = start;
                return found;
            };
            if !section.contains('.') && !is_signed && !self.is_closed() {
                self.at = start;
                return found;
            }
            match (is_range, found.last()) {
                (true, Some(first)) => {
                    let first = first.clone();
                    found.extend(range(&first, &section));
                }
                _ => found.push(section),
            }
        }
    }

    /// `Algorithm 9`, `Algorithms 13 to 15`, `correction 2`: what has a number of its own.
    fn parts(&mut self) -> Option<Vec<String>> {
        let start = self.at;
        for (words, name) in [
            (["algorithms ", "algorithm "], "Algorithm"),
            (["announcements ", "announcement "], "announcement"),
            (["corrections ", "correction "], "correction"),
        ] {
            if !self.eat_word(&words) {
                continue;
            }
            let mut found: Vec<u32> = Vec::new();
            loop {
                let before = self.at;
                let is_range = !found.is_empty() && self.eat(" to ");
                let is_next = found.is_empty()
                    || is_range
                    || self.eat(", and ")
                    || self.eat(" and ")
                    || self.eat(" or ")
                    || self.eat(", ");
                // `Algorithms 13 to 15, and 4.3` ends before the section.
                let is_section = |rest: &str| {
                    let rest = rest.trim_start_matches(|c: char| c.is_ascii_digit());
                    rest.strip_prefix('.').is_some_and(|rest| rest.starts_with(|c: char| c.is_ascii_digit()))
                };
                let is_part = is_next && !is_section(self.rest());
                let number =
                    if is_part { self.number().and_then(|number| number.parse().ok()) } else { None };
                match (number, found.last()) {
                    (Some(number), Some(first)) if is_range && *first < number && number - first < 100 => {
                        found.extend(first + 1..=number);
                    }
                    (Some(number), _) => found.push(number),
                    (None, _) => {
                        self.at = before;
                        break;
                    }
                }
            }
            if !found.is_empty() {
                return Some(found.into_iter().map(|number| format!("{name} {number}")).collect());
            }
        }
        self.at = start;
        None
    }

    /// Whether rules are named here, `, rule 3` or `, with rules 1 to 6`.
    fn has_rules(&self) -> bool {
        let rest = self.rest();
        let rest = [", with", " with", ","].iter().find_map(|word| rest.strip_prefix(word)).unwrap_or(rest);
        let numbers = [" rule ", " rules "].iter().find_map(|word| rest.strip_prefix(word));
        numbers.is_some_and(|rest| rest.starts_with(|c: char| c.is_ascii_digit()))
    }

    /// `rule 3` or `Rules 1–3`, which is here and not behind a section.
    fn stray_rule(&self) -> Option<String> {
        let rest = self.rest();
        let word = ["rules ", "rule ", "Rules ", "Rule "].into_iter().find(|word| rest.starts_with(word))?;
        let digits = rest[word.len()..].bytes().take_while(u8::is_ascii_digit).count();
        (digits > 0).then(|| rest[..word.len() + digits].to_string())
    }

    /// `, rule 3`, `, rules 1 to 3 and 5`, behind a section.
    fn rules(&mut self) -> Vec<usize> {
        if !self.has_rules() {
            return vec![];
        }
        self.eat(",");
        let is_one = self.eat(" rule ");
        self.eat(" rules ");
        let mut found: Vec<usize> = self.number().and_then(|own| own.parse().ok()).into_iter().collect();
        while !is_one && !found.is_empty() {
            let before = self.at;
            let is_range = self.eat(" to ") || self.eat("–");
            let is_next = is_range || [", and ", " and ", ", "].iter().any(|between| self.eat(between));
            // `rules 2 and 3, 4.1`: that is a section.
            let start = self.at;
            let is_section = self.section(false).is_some_and(|own| own.contains('.'));
            self.at = start;
            let number = if is_next && !is_section { self.number() } else { None };
            let number: Option<usize> = number.and_then(|own| own.parse().ok());
            match (number, found.last()) {
                (Some(number), Some(first)) if is_range && *first < number => {
                    found.extend(first + 1..=number)
                }
                (Some(number), _) => found.push(number),
                (None, _) => {
                    self.at = before;
                    break;
                }
            }
        }
        found
    }

    /// `, and 10.1` behind the rules of another section.
    fn next_section(&mut self) -> Option<String> {
        let start = self.at;
        let is_next = [", and ", " and ", ", "].iter().any(|between| self.eat(between));
        let found = if is_next { self.section(true) } else { None };
        // `, and 3 more` is none.
        let found = found.filter(|section| section.contains('.') || self.has_rules());
        if found.is_none() {
            self.at = start;
        }
        found
    }

    /// `erratum 5930`, `errata 6248 and 6977`.
    fn errata(&mut self) -> Option<Vec<u32>> {
        if !self.eat_word(&["erratum ", "errata "]) {
            return None;
        }
        let mut found = Vec::new();
        while let Some(number) = self.number().and_then(|number| number.parse().ok()) {
            found.push(number);
            if !(self.eat(", and ") || self.eat(", ") || self.eat(" and ")) {
                break;
            }
        }
        Some(found)
    }
}

/// The name of a draft, for all of its versions: `draft-ietf-tls-mldsa` of `draft-ietf-tls-mldsa-06`.
pub fn without_version(draft: &str) -> &str {
    match draft.rsplit_once('-') {
        Some((name, version)) if version.len() == 2 && version.bytes().all(|b| b.is_ascii_digit()) => name,
        _ => draft,
    }
}

/// The sections after `first` up to `last`, which are siblings: `2.1 to 2.4`. Otherwise only `last` is known.
fn range(first: &str, last: &str) -> Vec<String> {
    let split = |section: &str| -> Option<(String, u32)> {
        let (parent, number) =
            section.rsplit_once('.').map_or(("", section), |(parent, number)| (parent, number));
        Some((parent.to_string(), number.parse().ok()?))
    };
    match (split(first), split(last)) {
        (Some((parent, from)), Some((other, to))) if parent == other && from < to && to - from < 100 => {
            let dot = if parent.is_empty() { "" } else { "." };
            (from + 1..=to).map(|n| format!("{parent}{dot}{n}")).collect()
        }
        _ => vec![last.to_string()],
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn read(comment: &str, of: Option<&str>) -> Vec<String> {
        let places = citations(comment, of).places.into_iter();
        places.map(|place| place.text + ":" + place.section.as_deref().unwrap_or("*")).collect()
    }

    /// spec 004 FR25, spec 006 DEC-26: the number of one sentence cites no more than that, and not the section that it stands in; what a text of others says with a `/` is as it was.
    #[test]
    fn the_number_of_a_sentence_is_no_section() {
        assert_eq!(read("RFC 9000, 10.3.2/16", None), ["rfc9000:*"]);
        assert_eq!(read("RFC 9000, 10.3.2 and 10.3.3/4", None), ["rfc9000:10.3.2"]);
        assert_eq!(read("As it says (10.3.2/16).", Some("rfc9000")), [""; 0]);
        assert_eq!(
            read("So it is (10.3.2).\n[RFC 9000: 10.3.2/14, 16; 8.1/3 to 5]", Some("rfc9000")),
            ["rfc9000:10.3.2", "rfc9000:*"]
        );
        let labels = Labels::new();
        let all = references("Section 5.1/2 says so.", "rfc9000", &labels);
        assert_eq!(all.len(), 1);
    }

    /// spec 003 FR14, spec 004 FR25: the rules that a comment names behind a section, and how many words it has besides.
    #[test]
    fn rules_are_named_behind_their_section() {
        for (comment, rules, words) in [
            ("The first octet is even (X.690, 8.1.3.5, rule 3).", "x690:8.1.3.5#3", 5),
            ("X.690, 8.1, rules 1 to 3 and 5: so it is", "x690:8.1#1 x690:8.1#2 x690:8.1#3 x690:8.1#5", 3),
            ("so (10.1, rules 1, 2, and 4), 7 of them", "x690:10.1#1 x690:10.1#2 x690:10.1#4", 3),
            (
                "X.690, 10, rule 1, 10.2, rules 1 and 2, and 11.1, rule 3: a",
                "x690:10#1 x690:10.2#1 x690:10.2#2 x690:11.1#3",
                1,
            ),
            ("X.690, 8.1, rule 3, and 8.2 say so", "x690:8.1#3", 2),
            ("X.690, 8.1, with rules 1 and 2, and 8.2, rule 1", "x690:8.1#1 x690:8.1#2 x690:8.2#1", 0),
            ("(X.690, 8.1 with rule 1)", "x690:8.1#1", 0),
            ("X.690, 8.1, rule 2 and 5, rule 1, and 7 more", "x690:8.1#2 x690:5#1", 2),
            ("X.690, 8.1, rules 2 and 5, and annex A, rule 1", "x690:8.1#2 x690:8.1#5 x690:A#1", 1),
            ("X.690, 8.1, rules 1–3 and 5", "x690:8.1#1 x690:8.1#2 x690:8.1#3 x690:8.1#5", 0),
            ("X.690, 8.1 and 8.2, rule 3", "", 1),
            ("as it is there (see X.690, 8.1, rule 3)", "", 4),
            ("a rule 3, and X.690, 8.1: rule 4", "", 4),
        ] {
            let cited = citations(comment, Some("x690"));
            let of = |place: &Citation| {
                let section = place.section.clone().unwrap_or_default();
                let shown = place.rules.iter().map(|number| format!("{}:{section}#{number}", place.text));
                shown.collect::<Vec<_>>()
            };
            let shown: Vec<String> = cited.places.iter().flat_map(of).collect();
            assert_eq!(shown.join(" "), rules, "{comment}");
            assert_eq!(cited.words, words, "{comment}");
        }
        assert_eq!(read("X.690, 8.1, rule 3, and 8.2 say so", None), ["x690:8.1", "x690:8.2"]);
        let stray = |comment: &str| citations(comment, None).stray.join(", ");
        for (comment, expected) in [
            ("X.690, 8.1.3.5 (rule 3)", "rule 3"),
            ("X.690, 8.1.3.5: Rules 4 and 5 say so", "Rules 4"),
            ("rule 3 of X.690, 8.1.3.5", "rule 3"),
            ("X.690, 8.1.3.5, step 2, rule 3", "rule 3"),
            ("X.690, 8.1 and 8.2, rule 3", "rule 3"),
            ("X.690, 8.1.3.5, rules 3 and 4, with a rule for each; its rules; \"8.1, rule 1\"", ""),
        ] {
            assert_eq!(stray(comment), expected, "{comment}");
        }
        let of_all = |comment: &str| {
            let places = citations(comment, None).places.into_iter().filter(|place| place.rules.is_empty());
            places.filter_map(|place| place.section).collect::<Vec<_>>()
        };
        assert_eq!(of_all("X.690, 8.1, with rules 1 and 2, 8.2, rule 1, and 8.3"), ["8.1", "8.3"]);
        assert_eq!(of_all("X.690, 8.1 with rules of its own"), ["8.1"]);
    }

    /// spec 004 FR25: the places that a comment names, in every form that the libraries use.
    #[test]
    fn places_are_read() {
        for (comment, places) in [
            ("/-- The modulus (RFC 8032, 5.1). -/", "rfc8032:5.1"),
            ("RFC 8017, 3.1 and 3.2). -/", "rfc8017:3.1 rfc8017:3.2"),
            ("RFC 8439, 2.1 to 2.4: a stream cipher", "rfc8439:2.1 rfc8439:2.2 rfc8439:2.3 rfc8439:2.4"),
            ("RFC 8017, 3 to 5: keys", "rfc8017:3 rfc8017:4 rfc8017:5"),
            ("RFC 2104, 2): a key", "rfc2104:2"),
            ("RFC 2104, 2. -/", "rfc2104:2"),
            ("RFC 2104, 2 bytes", "rfc2104:*"),
            ("(RFC 1951 §3.2.2, RFC 7932 §3.2)", "rfc1951:3.2.2 rfc7932:3.2"),
            ("RFC 1950 §2.2, §9) Adler-32", "rfc1950:2.2 rfc1950:9"),
            ("RFC 3629, §3)", "rfc3629:3"),
            ("RFC 4648, sections 4 and 5)", "rfc4648:4 rfc4648:5"),
            ("section 5 of RFC 4648", "rfc4648:5"),
            ("appendix A of RFC 8878", "rfc8878:A"),
            ("RFC 8878, appendix A", "rfc8878:A"),
            ("RFC 8878's appendix A", "rfc8878:* rfc8878:A"),
            ("RFC 2104, appendix) in C", "rfc2104:appendix"),
            ("RFC 2104, A key", "rfc2104:*"),
            ("RFC 6979, A.2.5. -/", "rfc6979:A.2.5"),
            ("RFC 8017, 7.1.1, step 2, and 7.1.2", "rfc8017:7.1.1"),
            ("RFC 7748, 4.1; RFC 8032, 5.1", "rfc7748:4.1 rfc8032:5.1"),
            ("RFC 8017,\n   9.2) of", "rfc8017:9.2"),
            ("RFC 1320 and RFC 1321. Both", "rfc1320:* rfc1321:*"),
            ("FIPS 186-5, 6.4.1, step 2", "fips186-5:6.4.1"),
            ("FIPS 203, Appendix B", "fips203:B"),
            ("SP 800-38D, 6.2", "sp800-38d:6.2"),
            ("SEC 1, 2.3.3 and 2.3.4", "sec1:2.3.3 sec1:2.3.4"),
            ("X.690, 8.1.2", "x690:8.1.2"),
            ("FIPS 180-4, 5.1, X.690, 8.1", "fips180-4:5.1 x690:8.1"),
            ("RFC 5280, A.1 and X.509", "rfc5280:A.1 x509:*"),
            ("T.81, B.2.3", "t81:B.2.3"),
            ("T.4, 4.1.2, T.6, 2.2.1, and G.4", "t4:4.1.2 t6:2.2.1 t6:G.4"),
            ("RFC 80321a, RFCs", ""),
            ("draft-ietf-tls-mldsa-06, 3.1", "draft-ietf-tls-mldsa:3.1"),
            (
                "`draft-irtf-cfrg-hybrid-kems`, 5.2 and 5.3",
                "draft-irtf-cfrg-hybrid-kems:5.2 draft-irtf-cfrg-hybrid-kems:5.3",
            ),
            ("section 4 of draft-ietf-hpke-pq", "draft-ietf-hpke-pq:4"),
            ("a SPARC 5.1", ""),
            ("RFC 1952 §8) \"section 8.1.1 of V.42\" (§2.3.1)", "rfc1952:8 rfc1952:2.3.1"),
            ("RFC 8017, 7.1: a 15\" screen", "rfc8017:7.1"),
        ] {
            assert_eq!(read(comment, None).join(" "), places, "{comment}");
        }
    }

    /// spec 004 FR25: what a text gives a number besides its sections, and the texts whose numbers are not their names here.
    #[test]
    fn numbered_parts_are_cited() {
        for (comment, places) in [
            ("FIPS 203, Algorithm 9: the transform", "fips203:Algorithm 9"),
            ("FIPS 203, Algorithms 9 and 10", "fips203:Algorithm 9 fips203:Algorithm 10"),
            (
                "FIPS 203, Algorithms 13 to 15, and 4.3",
                "fips203:Algorithm 13 fips203:Algorithm 14 fips203:Algorithm 15",
            ),
            (
                "FIPS 204, 7.1, and its Algorithm 9 (algorithm 10)",
                "fips204:7.1 fips204:Algorithm 9 fips204:Algorithm 10",
            ),
            ("(Algorithm 14)", "rfc8032:Algorithm 14"),
            ("FIPS 186-5, correction 2", "fips186-5:correction 2"),
            (
                "FIPS 204, corrections 1, 3 and 12",
                "fips204:correction 1 fips204:correction 3 fips204:correction 12",
            ),
            ("FIPS 203, announcement 7", "fips203:announcement 7"),
            ("FIPS 203, Algorithm A of the paper", "fips203:*"),
            ("a PNG image (PNG 3 §11.2.1 and §D) and PNG 30", "png:11.2.1 png:D"),
            ("SP 800-38A-Add, 2", "sp800-38a-add:2"),
            ("SEC 2 version 1.0, 2.1; SEC 2, 2.1", "sec2-1.0:2.1 sec2:2.1"),
            ("GB/T 32918.1, 4.2.8, and GB/T 32918.5, A.2", "sm2-1:4.2.8 sm2-5:A.2"),
            ("GB/T 32905, 5.3; GB/T 32907, 6.1", "sm3:5.3 sm4:6.1"),
            ("the Khronos Data Format Specification, §23.14.2", "khronos-data-format:23.14.2"),
            ("GLSL ES 3.00, §5.9, and OpenGL ES 2.0, §3.8.2", "glsl-es-3.00:5.9 opengl-es-2.0:3.8.2"),
            ("§4 of GLSL ES 1.00 and OpenGL ES 3.0 (§2.9)", "glsl-es-1.00:4 opengl-es-3.0:2.9"),
            ("PKCS #3, 7.1; WAP-261-WTLS, 11.2", "pkcs3:7.1 wtls:11.2"),
            ("ICC.1:2022, 10.6 and Annex F.1; ICC.1:2001-04, 6.5.3", "icc:10.6 icc:F.1 icc-v2:6.5.3"),
            // What it has for sections are words, and a comment names them with a number behind them.
            ("zic(8), and a list of it, [zic(8): FILES/5, 6; tzset-FILES/1]", "zic:* zic:*"),
            (
                "[MS-NLMP], 3.3.1; [BLAKE2], 2.1; [SipHash], 2; [RIPEMD-160], 3.1",
                "ms-nlmp:3.3.1 blake2:2.1 siphash:2 ripemd160:3.1",
            ),
        ] {
            assert_eq!(read(comment, Some("rfc8032")).join(" "), places, "{comment}");
        }
    }

    /// spec 004 FR25: a section without a text is one of the text that the comment names last, or else of the one that the
    /// file is about.
    #[test]
    fn sections_without_a_text() {
        let of = Some("rfc8032");
        for (comment, places) in [
            ("The 32 bytes of a point (5.1.2): y", "rfc8032:5.1.2"),
            ("(5.1.7, step 1)", "rfc8032:5.1.7"),
            ("what 5.1.7 says", ""),
            ("(4.5 MB), f(1.2), (3)", ""),
            ("(3.1 and 3.2)", "rfc8032:3.1 rfc8032:3.2"),
            ("§3 and §5.1", "rfc8032:3 rfc8032:5.1"),
            ("RFC 7748, 4.1, and its ladder (5.2)", "rfc7748:4.1 rfc7748:5.2"),
            // Of a text that has no name here, and not of the one that the file is about.
            ("a color (CSS Color 4 §2), by 5.1 (Infra §8, 9), (HTML §4.12.5.4) and (§3)", ""),
            ("In §3.2 and Ed25519ph (§5.1)", "rfc8032:3.2 rfc8032:5.1"),
            ("the first example of T.81's §A.1.1", "t81:* t81:A.1.1"),
        ] {
            assert_eq!(read(comment, of).join(" "), places, "{comment}");
        }
        assert_eq!(read("(5.1.2)", None), Vec::<String>::new());
        assert_eq!(text_of_a_file("RFC 8032, 5.1: Ed25519 (5.1.3)"), Some("rfc8032".into()));
        assert_eq!(text_of_a_file("RFC 1320, 3.1) and MD5 (RFC 1321, 3.1)"), None);
        assert_eq!(text_of_a_file("Points of a curve"), None);
    }

    /// spec 004 FR25: the sections that a text refers to, of itself and of others.
    #[test]
    fn references_are_read() {
        let labels = [("HTTP", Some("rfc9110")), ("RTP", None), ("3", Some("rfc4566"))];
        let labels = labels.map(|(label, text)| (label.to_string(), text.map(str::to_string))).into();
        let read = |prose: &str| {
            let of = |place: Citation| place.text + ":" + place.section.as_deref().unwrap_or("*");
            references(prose, "rfc9180", &labels).into_iter().map(of).collect::<Vec<_>>().join(" ")
        };
        assert_eq!(read("As in RFC 5280, the key (see Section 5.1.3) is"), "rfc5280:* rfc9180:5.1.3");
        assert_eq!(
            read("Sections 4.1 and 4.2 of RFC 8017 and Section 7"),
            "rfc8017:4.1 rfc8017:4.2 rfc9180:7"
        );
        assert_eq!(read("RFC 8017, Section\n   7.1; RFC 8446 (Section 4)"), "rfc8017:7.1 rfc8446:4");
        assert_eq!(read("Appendix A.2 has 5.1 MB in (3.1). See Section 3 of [X]."), "rfc9180:A.2 [X]:3");
        // By the label of a text, in all the forms that RFCs have.
        for (prose, places) in [
            ("[RFC8446], Section 7.1, and Section 4.2.8 of [RFC-8446]", "rfc8446:7.1 rfc8446:4.2.8"),
            ("(Sections 5.1 and 5.2 of [HTTP])", "rfc9110:5.1 rfc9110:5.2"),
            ("[RFC5280] (see Appendix A.1) or [RFC1034 Section 4.3.4]", "rfc5280:A.1 rfc1034:4.3.4"),
            ("Appendix B.2.1. of [RFC8017]", "rfc8017:B.2.1"),
            ("Section 6.2.2 of the RTP/AVPF profile [RTP]", "[RTP]:6.2.2"),
            ("Section 6.2 of the RTP specification.  It", "[the RTP specification]:6.2"),
            ("Annexes D and E to ITU-T Recommendation G.729", "g729:D g729:E"),
            ("Annex A to G.723.1, H.263 (2000) Appendix I and G.729 Annex D", "g723.1:A h263:I g729:D"),
            ("the symmetric part P(z), Section 3 to compute it", "rfc9180:3"),
            (
                "Section 5 of this document, and Section 4 in the case when [HTTP]",
                "rfc9180:5 rfc9180:4 rfc9110:*",
            ),
            ("as in [HTTP] and [3], but not in x[3], [0..7] or [in]", "rfc9110:* rfc4566:*"),
        ] {
            assert_eq!(read(prose), places, "{prose}");
        }
        assert_eq!(read("NIST Special Publication 800-38D, Section 6.2"), "sp800-38d:6.2");
    }

    /// spec 004 FR25: what stands behind `see` is mentioned, and nothing says that it is transcribed.
    #[test]
    fn mentions_are_no_citations() {
        for (comment, places) in [
            (
                "RFC 8032, 5.1.7, as TLS does (see RFC 9846, 4.3.3, and RFC 9421, 3.3.6) and (5.1.3)",
                "rfc8032:5.1.7 rfc9421:5.1.3",
            ),
            ("See RFC 9846, 4.3.3. The rule of RFC 8032, 5.1.7.", "rfc8032:5.1.7"),
            ("cf. section 5 of RFC 4648; (RFC 4648, 4)", "rfc4648:4"),
            ("foresee RFC 4648, 4", "rfc4648:4"),
        ] {
            assert_eq!(read(comment, None).join(" "), places, "{comment}");
        }
        assert_eq!(citations("see RFC 4648, 4", None).texts, ["rfc4648".to_string()].into());
        assert_eq!(text_of_a_file("Keys (see RFC 8032, 5.1)"), Some("rfc8032".into()));
    }

    /// spec 004 FR25: errata by their numbers.
    #[test]
    fn errata_are_read() {
        let errata = |comment: &str| citations(comment, None).errata.into_iter().collect::<Vec<_>>();
        assert_eq!(errata("which erratum 9266, held for a next version"), [9266]);
        assert_eq!(errata("Errata 6248 and 6977 of RFC 7932"), [6248, 6977]);
        assert_eq!(errata("two errata of RFC 1951"), Vec::<u32>::new());
    }
}
