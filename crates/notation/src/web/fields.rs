//! What the structs and the objects of a text have (spec 020 FR1): “A request has an associated ⟦method⟧ (a method). Unless stated otherwise it is
//! `GET`.”, and under the terms of a list, “Elements have an associated: ⟦namespace⟧ | Null or a non-empty string.”
//!
//! Each is an entry with one member, `[[method]]: byte sequence default …`: whose it is stands in what introduces it, and what the rest of the sentence
//! says is read with the phrases of `[holds]`, its type and its first value. As with steps, the check reads the words again and the round trip prints
//! them back. A sentence that says neither a type nor a first value has no entry: that something has it is what the definition means already.

use super::*;
use crate::file::Members;
use crate::flow::value::Name as Interned;
use crate::term::head;
use crate::vocabulary::Meaning;
use notation::whatwg::{DEFINES, Other};

/// A sentence about something that a struct or an object has.
#[derive(Clone, Debug)]
pub struct Held {
    pub id: String,
    pub section: String,
    /// What it is of, and what it is called there.
    pub of: String,
    pub field: String,
    /// The words that introduce it, and what the rest says about it.
    pub intro: Text,
    pub rest: Text,
}

impl Held {
    /// The entry, with what it holds.
    pub fn entry(&self, kind: &Term) -> Entry {
        let member = Term::node(
            "member",
            vec![Term::node("fieldname", vec![Term::word(&self.field)]), kind.clone(), Term::List(vec![])],
        );
        let members = Members { kind: "fields", of: self.of.clone(), all: vec![member], table: None };
        Entry {
            source: Source::Clause,
            clause: Clause { id: self.id.clone(), items: vec![Item::Members(members)], of: None },
            words: self.intro.to_string(),
            ignores: vec![],
            why: String::new(),
            chosen: String::new(),
        }
    }
}

/// What an entry says that something has: whose it is, its name and what it holds.
pub fn member_of(entry: &Entry) -> Option<(&str, &str, &Term)> {
    let [Item::Members(members)] = entry.clause.items.as_slice() else { return None };
    let [member] = members.all.as_slice() else { return None };
    let [name, kind, _] = member.parts() else { return None };
    Some((&members.of, name.parts().first()?.text(), kind))
}

/// Everything that an entry says that something has, each with whose it is and what it holds. One of our own can have several, where a text lists them: “Each `Module` object has the following internal slots:”.
pub fn all_members_of(entry: &Entry) -> Vec<(&str, &str, &Term)> {
    let mut out = Vec::new();
    for item in &entry.clause.items {
        let Item::Members(members) = item else { continue };
        for member in &members.all {
            if let [name, kind, ..] = member.parts()
                && let Some(name) = name.parts().first()
            {
                out.push((members.of.as_str(), name.text(), kind));
            }
        }
    }
    out
}

/// The names of all fields and slots that something gives a value: a text that says that something has it, a step that makes a Record or sets a field, ECMA-262, and the modules of the host. What none of
/// them names is a word that means a field which nothing has.
pub fn given(library: &Library, root: &Path) -> Result<BTreeSet<Interned>> {
    let mut known: BTreeSet<Interned> = BTreeSet::new();
    for of_a_text in in_parallel(&library.webs, |web| given_in(&web.corrected()?)) {
        known.extend(of_a_text?);
    }
    known.extend(library.fields_of_the_language()?);
    known.extend(names::named_by_the_host(root)?.iter().map(|name| head(name)));
    Ok(known)
}

/// The names of the fields that some parts have at all, whether their steps give them or read them.
pub fn names_in(parts: &[Transcribed]) -> BTreeSet<Interned> {
    let mut out = BTreeSet::new();
    for item in parts.iter().flat_map(|part| &part.clauses).flat_map(|clause| &clause.items) {
        match item {
            Item::Members(members) => out.extend(named_in(members)),
            Item::Algorithm(_, lines) | Item::Rule(_, lines) => {
                let mut steps = Vec::new();
                crate::layout::all_steps(lines, &mut steps);
                steps.iter().for_each(|term| fields_in(term, &mut out));
            }
            _ => {}
        }
    }
    out
}

/// The same of some parts alone: what their entries say that something has, and what their steps give.
pub fn given_in(parts: &[Transcribed]) -> Result<BTreeSet<Interned>> {
    let mut out = BTreeSet::new();
    for item in parts.iter().flat_map(|part| &part.clauses).flat_map(|clause| &clause.items) {
        // A row of a table is a Record with the headings as its fields, and a cell can have one.
        if let Some(table) = item.table() {
            out.extend(table.columns.iter().map(|name| head(name)));
            table.rows.iter().for_each(|row| fields_given(row, &mut out));
        }
        match item {
            Item::Members(members) => out.extend(named_in(members)),
            Item::Algorithm(_, lines) | Item::Rule(_, lines) => {
                let mut steps = Vec::new();
                crate::layout::all_steps(lines, &mut steps);
                steps.iter().for_each(|term| fields_given(term, &mut out));
            }
            _ => {}
        }
    }
    Ok(out)
}

fn named_in(members: &Members) -> impl Iterator<Item = Interned> {
    members.all.iter().filter_map(|one| Some(head(one.parts().first()?.parts().first()?.text())))
}

/// The names of the fields that a step gives a value: those of the Records that it makes, and one that it sets.
fn fields_given(term: &Term, out: &mut BTreeSet<Interned>) {
    match term {
        Term::Node("init", parts) => drop(out.insert(head(parts[0].text()))),
        Term::Node("set", parts) => {
            if let Term::Node("field", of) = &parts[0] {
                out.insert(head(of[1].text()));
            }
        }
        _ => {}
    }
    term.parts().iter().for_each(|part| fields_given(part, out));
}

/// The names of the fields in a term.
fn fields_in(term: &Term, out: &mut BTreeSet<Interned>) {
    match term {
        Term::Node("field" | "hasfield" | "hasslot", parts) => drop(out.insert(head(parts[1].text()))),
        Term::Node("fieldname" | "init", parts) => drop(out.insert(head(parts[0].text()))),
        _ => {}
    }
    term.parts().iter().for_each(|part| fields_in(part, out));
}

/// The readings of what a sentence says that something holds, the one with the largest phrases first.
pub fn readings_of(language: Language, rest: &Text) -> Vec<Term> {
    let mut found = read::every(language, "holds", rest).unwrap_or_default();
    let least = found.first().map(|(_, cost)| *cost);
    found.retain(|(_, cost)| Some(*cost) == least);
    found.into_iter().map(|(term, _)| term).collect()
}

/// What the subject of a sentence is called: the interface or the struct that its first link leads to, or its words.
fn named(words: &Vocabulary, standard: &str, subject: &Text) -> Option<String> {
    let link = subject.links().iter().find(|link| {
        let target = link
            .target
            .strip_prefix(DEFINES)
            .map_or_else(|| vocabulary::target(standard, &link.target), |id| format!("{standard}#{id}"));
        matches!(words.meaning(&target), Some(Meaning::Interface(_) | Meaning::Thing(_) | Meaning::Kind(_)))
    });
    if let Some(link) = link {
        let target = link
            .target
            .strip_prefix(DEFINES)
            .map_or_else(|| vocabulary::target(standard, &link.target), |id| format!("{standard}#{id}"));
        let Some(Meaning::Interface(name) | Meaning::Thing(name) | Meaning::Kind(name)) =
            words.meaning(&target)
        else {
            return None;
        };
        return Some(name.clone());
    }
    let plain = subject.trim();
    let bare = ["A ", "An ", "Each ", "Every ", "The ", "All "]
        .iter()
        .find_map(|start| plain.strip_prefix(start))
        .unwrap_or(plain);
    let bare: String =
        bare.chars().map(|c| if c.is_ascii_alphanumeric() || c == '-' { c } else { ' ' }).collect();
    let bare = bare
        .split_whitespace()
        .filter(|word| !matches!(*word, "object" | "objects"))
        .collect::<Vec<_>>()
        .join(" ");
    // “There are two ways to create pipelines: ⟦immediate pipeline creation⟧ …” is about no thing that has them.
    (!bare.is_empty() && bare != "There" && bare.split(' ').count() < 7).then_some(bare)
}

/// Whose something is that a sentence says at a place: what stands in front of “has”, or what the paragraph is about when that is “It”.
fn owner(words: &Vocabulary, standard: &str, paragraph: &Text, at: usize) -> Option<String> {
    let mut start = 0;
    for sentence in sentences(paragraph) {
        let from = start + paragraph[start..].find(&*sentence)?;
        let end = from + sentence.len();
        start = end;
        if end < at {
            continue;
        }
        let verb = [
            " has ",
            " have ",
            " is a ",
            " is an ",
            " are ",
            " consists of ",
            " consists of:",
            " have:",
            " has:",
            " represents ",
            " includes ",
            " can have ",
            " also has ",
            " also have ",
        ]
        .iter()
        .filter_map(|verb| sentence.find(verb))
        .filter(|verb| from + verb < at)
        .min()?;
        let subject = sentence.slice(0, verb);
        let is_one = !matches!(subject.trim(), "It" | "They" | "These" | "These objects" | "Those" | "This");
        return match is_one {
            true => named(words, standard, &subject),
            false => named(words, standard, &paragraph.slice(0, from)),
        };
    }
    None
}

/// Where what is said of a definition ends that stands in the middle of a paragraph: behind its parentheses, or behind the sentence that says its first
/// value. Nothing when neither is said.
fn end_of_what_is_said(text: &str, from: usize) -> Option<usize> {
    const FIRST: &[&str] = &[
        "Unless stated otherwise",
        "Unless otherwise stated",
        "Unless specified otherwise",
        "It is initially",
        "Initially",
        "They are initially",
    ];
    let rest = &text[from..];
    let mut end = 0;
    if rest.starts_with(" (") {
        let mut depth = 0usize;
        end = rest.char_indices().find_map(|(at, c)| {
            match c {
                '(' => depth += 1,
                ')' => depth -= 1,
                _ => {}
            }
            (c == ')' && depth == 0).then_some(at + 1)
        })?;
    }
    let sentence_end = |from: usize| {
        let mut quoted = false;
        rest[from..].char_indices().find_map(|(at, c)| {
            quoted ^= c == '"' || c == '`';
            let end = from + at + c.len_utf8();
            let is_last = rest[end..].is_empty() || rest[end..].starts_with(' ');
            (c == '.' && !quoted && is_last).then_some(end)
        })
    };
    // “⟦index⟧, a number, initially 0. It is the position …”, “⟦suffix⟧, a string, which must be set upon creation.”: the type stands behind a comma, and the sentence says all of it.
    if end == 0 && [", a ", ", an ", ", null or ", ", either "].iter().any(|start| rest.starts_with(start)) {
        return sentence_end(0).or(Some(rest.len())).map(|end| from + end);
    }
    // “(a list), initially empty.”, “, which is initially null.”
    if [", initially ", ", which is initially ", ", which is ", ", that is initially "]
        .iter()
        .any(|start| rest[end..].starts_with(start))
    {
        let end = sentence_end(end)?;
        // “, which is *"follow"*, *"error"*, or *"manual"*. Unless stated otherwise, it is *"follow"*.”
        let goes_on =
            rest[end..].starts_with(' ') && FIRST.iter().any(|start| rest[end + 1..].starts_with(start));
        let end = if goes_on { sentence_end(end + 1)? } else { end };
        return Some(from + end);
    }
    if rest[end..].starts_with(". ") && FIRST.iter().any(|start| rest[end + 2..].starts_with(start)) {
        return sentence_end(end + 2).map(|end| from + end);
    }
    // “(null or a shadow root). It is null unless otherwise stated.” says the first value at its beginning.
    if rest[end..].starts_with(". It is ")
        && let Some(last) = sentence_end(end + 2)
        && [" unless otherwise stated.", " unless stated otherwise."]
            .iter()
            .any(|words| rest[..last].ends_with(words))
    {
        return Some(from + last);
    }
    match end {
        0 => None,
        end if rest[end..] == *"." => Some(from + end + 1),
        end => Some(from + end),
    }
}

/// The slot that some words are: `[[command_list]]`.
fn slot_in(words: &str) -> Option<String> {
    let name = words.trim().trim_matches('`').strip_prefix("[[")?.strip_suffix("]]")?;
    Some(name.to_string())
}

/// The slots that the terms of a page define and that nothing here has read, each with its words. What `of_text` finds can only say how much of itself is read.
pub fn unread(page: &Standard, read: &BTreeSet<String>) -> Vec<(String, String)> {
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    let paragraphs =
        page.said().iter().filter(|other| other.aside.is_none() && other.kind == OtherKind::Paragraph);
    for id in paragraphs.flat_map(|other| other.ids.iter().chain(&other.terms)) {
        if read.contains(id) || !seen.insert(id) {
            continue;
        }
        let Ok(all) = page.paragraph(id) else { continue };
        let term = all.slice(0, all.find(" | ").unwrap_or(all.len()));
        let is_slot = term.links().iter().any(|link| {
            link.target.strip_prefix(DEFINES) == Some(id)
                && link.start == 0
                && slot_in(&term.slice(0, link.end)).is_some()
        });
        if is_slot {
            out.push((id.clone(), term.to_string()));
        }
    }
    out
}

/// Whose a term says that it is: `<dfn data-dfn-for="GPURenderBundle" id=…>[[layout]]</dfn>, of type …` (WebGPU §18.1). Not every list of terms has a sentence in front of it.
fn owner_of_the_term(page: &Standard, words: &Vocabulary, id: &str) -> Option<String> {
    let named = page.is_for(id)?;
    // `adapter/[[state]]` is about the values of a slot.
    (!named.contains('/')).then(|| words.interface_named(&named).map_or(named.clone(), str::to_string))
}

/// What the definition with an id says that something has: its field, whose it is, and what is said about it.
pub fn of_definition(page: &Standard, words: &Vocabulary, standard: &str, id: &str) -> Option<Held> {
    let section = |other: &Other| {
        other.under.get(1).or(other.under.last()).cloned().unwrap_or_else(|| other.heading.clone())
    };
    // The words of a term say all of it: whose it is stands in the term, or in the sentence in front of the list.
    let term = page.paragraph(id).ok().and_then(|all| {
        let term = all.slice(0, all.find(" | ").unwrap_or(all.len()));
        let link = term.links().iter().find(|link| link.target.strip_prefix(DEFINES) == Some(id))?;
        let said = term.slice(link.end, term.len()).trimmed();
        let is_all = link.start == 0 && (said.starts_with(',') || said.starts_with("of type "));
        is_all.then(|| (term.slice(0, link.end), said))
    });
    // A slot has the name that the term gives it, also where steps ask an operation for its value.
    let own = term.as_ref().and_then(|(own, _)| slot_in(own));
    let field = match (words.meaning(&format!("{standard}#{id}")), &own) {
        (Some(Meaning::Member(field)), _) => field,
        (_, Some(own)) => own,
        _ => return None,
    };
    if let Some((own, rest)) = term {
        // “A URL pattern is a struct with the following items: • ⟦protocol component⟧, a component” (URL Pattern §1.3): a point can say all of it, too, and whose it is stands in front of its list.
        let point = || page.said().iter().find(|one| one.ids.iter().any(|own| own == id))?.point_of;
        let before = page
            .described_as(id)
            .and_then(|(_, before)| before)
            .or_else(|| point().map(|at| &page.said()[at]));
        let introduced = before.and_then(|before| {
            Some((owner(words, standard, &before.text, before.text.len())?, before.text.clone()))
        });
        let (of, intro) = match introduced {
            Some(both) => both,
            None => (owner_of_the_term(page, words, id)?, own),
        };
        let heading = page
            .said()
            .iter()
            .find(|one| one.terms.iter().any(|own| own == id) || one.ids.iter().any(|own| own == id));
        let section = heading.map_or_else(|| of.clone(), section);
        return Some(Held { id: id.to_string(), section, of, field: field.clone(), intro, rest });
    }
    if let Some((one, Some(before))) = page.described_as(id) {
        let of = owner(words, standard, &before.text, before.text.len())?;
        // “⟦task destination⟧ (default null) | Null, a global object, or a parallel queue.” (Fetch §2): the term says what it is at first.
        let first = page.paragraph(id).ok().and_then(|all| {
            let term = all.slice(0, all.find(" | ")?);
            Some(term.slice(term.find("(default ")?, term.len()))
        });
        let said = one.with_points();
        return Some(Held {
            id: id.to_string(),
            section: section(one),
            of,
            field: field.clone(),
            intro: before.text.clone(),
            rest: first.map_or_else(|| said.clone(), |first| Text::of(&[&said, &" ", &first])),
        });
    }
    let other = page
        .said()
        .iter()
        .find(|other| other.kind == OtherKind::Paragraph && other.ids.iter().any(|own| own == id))?;
    let text = &other.text;
    let link = text.links().iter().find(|link| link.target.strip_prefix(DEFINES) == Some(id))?;
    // A point of the list behind “A `URL` object has an associated:” begins with the term: “⟦query object⟧: a `URLSearchParams` object.”
    if let Some(before) = other.point_of.map(|at| &page.said()[at])
        && link.start == 0
        && let Some(rest) = text[link.end..].strip_prefix(": ")
    {
        return Some(Held {
            id: id.to_string(),
            section: section(other),
            of: owner(words, standard, &before.text, before.text.len())?,
            field: field.clone(),
            intro: before.text.clone(),
            rest: text.slice(text.len() - rest.len(), text.len()),
        });
    }
    // Or it says what one has: “A body consists of: • A ⟦source⟧ (null or a byte sequence), initially null.” (Fetch §2.2.4)
    if let Some(before) = other.point_of.map(|at| &page.said()[at])
        && matches!(&text[..link.start], "A " | "An " | "a " | "an ")
        && [" consists of:", " has:", " have:"].iter().any(|end| before.text.trim_end().ends_with(end))
    {
        return Some(Held {
            id: id.to_string(),
            section: section(other),
            of: owner(words, standard, &before.text, before.text.len())?,
            field: field.clone(),
            intro: before.text.clone(),
            rest: text.slice(link.end, text.len()).trimmed(),
        });
    }
    let (from, end) = match what_both_are(text, link.end) {
        Some(said) => said,
        None => (link.end, end_of_what_is_said(text, link.end)?),
    };
    Some(Held {
        id: id.to_string(),
        section: section(other),
        of: owner(words, standard, text, link.start)?,
        field: field.clone(),
        intro: text.slice(0, link.end),
        rest: text.slice(from, end).trimmed(),
    })
}

/// What is said of two things together: “… has a requested and a quota, both numbers or null. They are both initially null.”, from “both” on. `from` is
/// behind the first of them, or behind the second.
fn what_both_are(text: &Text, from: usize) -> Option<(usize, usize)> {
    let sentence = text[from..].find(". ").map_or(text.len(), |at| from + at + 1);
    let both = from + text[from..sentence].find(", both ")? + 2;
    // Nothing else stands in front of it than the other one, behind an “and”.
    let between = &text[from..both - 2];
    let second = between.is_empty() || {
        let other = text.links().iter().find(|link| link.start >= from && link.end <= both)?;
        matches!(&text[from..other.start], " and " | " and a " | " and an ")
            && text[other.end..both - 2].is_empty()
    };
    let also = text[sentence..].strip_prefix(" They are both initially ").and_then(|rest| rest.find('.'));
    let end = sentence + also.map_or(0, |at| " They are both initially ".len() + at + 1);
    second.then_some((both, end))
}

/// All that a text says that something has, without what has an entry.
pub fn of_text(web: &Web, page: &Standard, words: &Vocabulary, known: &BTreeSet<String>) -> Vec<Held> {
    let mut seen = known.clone();
    let mut out = Vec::new();
    for other in
        page.said().iter().filter(|other| other.aside.is_none() && other.kind == OtherKind::Paragraph)
    {
        // A term whose description is a list of values has no paragraph of its own.
        for id in other.ids.iter().chain(&other.terms) {
            if seen.insert(id.clone()) {
                out.extend(of_definition(page, words, &web.name, id));
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    const BOOK: &str = "[atom]\nnull\n  null\nfalse\n  false\n[kind]\nString\n  a string\nBoolean\n  a boolean\n[onetype]\n$t\n  $t:kind\n@tvalue($v)\n  $v:atom {value}\n\
        [type]\n@teither($ts)\n  $ts:onetype{,or}\n[holds]\n$t\n  ($t:type).\n  $t:Type.\n$t default $v\n  ($t:type). Unless stated otherwise it is $v:single.\n  $t:Type, initially $v:single.\n";

    /// What the definitions of a page say that something has, each as it stands in an entry.
    fn found(page: &str) -> Vec<String> {
        let page = Standard::parse(page).expect("the page reads");
        let book = Phrasebook::parse(BOOK).expect("the phrasebook reads");
        let mut words = Vocabulary::default();
        words.add("a", &page.definitions());
        let one = |id: &str| {
            let held = of_definition(&page, &words, "a", id)?;
            let language = Language { book: &book, vocabulary: &words, standard: "a", own: None };
            let kinds: Vec<String> = readings_of(language, &held.rest).iter().map(print::ty).collect();
            Some(format!("{}.[[{}]]: {} | {}", held.of, held.field, kinds.join(" ∥ "), held.rest))
        };
        let ids = page.said().iter().flat_map(|other| &other.ids).filter(|id| id.starts_with("own-"));
        ids.filter_map(|id| one(id)).collect()
    }

    /// spec 020 FR1: what a sentence says that a struct has is a field of it, with its type and its first value; what follows about something else
    /// is not of it.
    #[test]
    fn a_struct_has_what_its_sentences_say() {
        let page = "<h2 id=h>1. H</h2><p>A <dfn id=thing>thing</dfn> is a struct.\
            <p>A <a href=#thing>thing</a> has an associated <dfn id=own-name>name</dfn> (null or a string). Unless stated otherwise it is null. It is shown.\
            <p>A <a href=#thing>thing</a> has an associated <dfn id=own-mark>mark</dfn> (a boolean).";
        assert_eq!(
            found(page),
            [
                "thing.[[name]]: (null | String) default null | (null or a string). Unless stated otherwise it is null.",
                "thing.[[mark]]: Boolean | (a boolean)."
            ]
        );
    }

    /// spec 020 FR1: an entry of our own can have several slots, as a text lists them, and its objects have each of them.
    #[test]
    fn an_entry_of_our_own_has_all_of_its_slots() {
        let text = "helper a: “Each `Hat` object has the following internal slots:”\n\n  fields Hat\n    [[top]]: Number\n    [[brim]]: (null | String) default null\n";
        let entries = parse(text).expect("the entry reads");
        let all = all_members_of(&entries[0]).into_iter().map(|(of, name, _)| (of, name)).collect::<Vec<_>>();
        assert_eq!(all, [("Hat", "top"), ("Hat", "brim")]);
        assert!(member_of(&entries[0]).is_none());
    }

    /// spec 022 FR5, spec 002 FR7 (CSS Syntax 3 §4): the value of a `delim-token` is a code point, so that `one.[[value]] is "<"` never holds. Comparisons in `@media` ended every run by three of these.
    #[test]
    fn no_sign_of_css_is_compared_with_a_string() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../spec-data");
        let inside = |at: &std::path::Path| {
            std::fs::read_dir(at).into_iter().flatten().flatten().map(|one| one.path())
        };
        let files = inside(&root).flat_map(|text| inside(&text)).flat_map(|version| inside(&version));
        let (mut seen, mut wrong) = (0, Vec::new());
        for file in files.filter(|file| file.extension().is_some_and(|name| name == "notation")) {
            let text = std::fs::read_to_string(&file).unwrap();
            for (at, line) in text.lines().enumerate().filter(|(_, line)| line.contains("\"delim-token\"")) {
                seen += 1;
                // Its own line, and those that stand under its condition.
                let depth = line.len() - line.trim_start().len();
                let under =
                    text.lines().skip(at + 1).take_while(|next| next.len() - next.trim_start().len() > depth);
                let compares = |one: &str| {
                    one.match_indices(".[[value]] is ").any(|(place, what)| {
                        let rest = one[place + what.len()..]
                            .trim_start_matches("not ")
                            .trim_start_matches("one of (");
                        // A sign is one character that is no letter.
                        let mut signs = rest.strip_prefix('"').into_iter().flat_map(str::chars);
                        signs.next().is_some_and(|sign| !sign.is_alphanumeric() && sign != '"')
                            && signs.next() == Some('"')
                    })
                };
                if std::iter::once(line).chain(under).any(compares) {
                    wrong.push(format!("{}:{}: {}", file.display(), at + 1, line.trim()));
                }
            }
        }
        assert!(seen > 10, "{seen} lines about signs");
        assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    }

    /// spec 020 FR1, spec 002 FR13: `index of a list { … }` is no Record, so a run would stop at an operation `index`.
    #[test]
    fn the_name_of_a_record_has_no_of_in_it() {
        let of = |name: &str| {
            parse(&format!("helper a: a hat\n\n  operation Hat(x)\n    return {name} {{ [[top]]: x }}\n"))
        };
        assert!(of("hat index").is_ok());
        let why = format!("{:#}", of("index of a hat").unwrap_err());
        assert!(why.contains("can't have `of` in it"), "{why}");
    }

    /// spec 020 FR1, spec 002 FR13: what a slot has at first is not lost when it can have values of several types: without parentheses around these the value belongs to the last one.
    #[test]
    fn what_a_slot_has_at_first_is_said_of_all_its_types() {
        let of = |line: &str| parse(&format!("helper a: a hat\n\n  fields Hat\n    {line}\n"));
        assert!(of("[[brim]]: (~wide~ | ~narrow~) default ~wide~").is_ok());
        let why = format!("{:#}", of("[[brim]]: ~wide~ | ~narrow~ default ~wide~").unwrap_err());
        assert!(why.contains("put these in parentheses"), "{why}");
    }

    /// spec 020 FR1: under a list of terms, whose they are stands in what introduces the list.
    #[test]
    fn the_terms_of_a_list_are_fields_of_what_introduces_it() {
        let page = "<h2 id=h>1. H</h2><p>A <dfn id=thing>thing</dfn> is a struct.<p>A <a href=#thing>thing</a> has an associated:\
            <dl><dt><dfn id=own-name>name</dfn><dd>A string.<dt><dfn id=own-mark>mark</dfn><dd>A boolean, initially false.</dl>";
        assert_eq!(
            found(page),
            [
                "thing.[[name]]: String | A string.",
                "thing.[[mark]]: Boolean default false | A boolean, initially false."
            ]
        );
    }

    /// spec 020 FR1: a term can say all of it itself, with the type of its values and what it is at first (WebGPU §13.1). A name in the font of code between brackets is read by
    /// itself; `<GPU command>` without it is one word, as a tag would be, so a phrase has it as it stands.
    #[test]
    fn a_term_says_what_it_holds() {
        let book = format!(
            "{}[bare]\nBoolean\n  boolean {{plain}}\n  `boolean` {{code}}\nList of $k\n  list<$k:bare> {{list}}\nList of GPU command\n  list<GPU command> {{commands}}\n[holds]\n$t\n  , of type $t:bare {{of-type}}\n  , of type $t:bare, readonly {{readonly}}\n",
            BOOK
        );
        let book = Phrasebook::parse(&book).expect("the phrasebook reads");
        let page = "<h2 id=h>1. H</h2><p>A <dfn id=thing>thing</dfn> is a struct.<p>A <a href=#thing>thing</a> has the following properties:\
            <dl><dt><dfn id=own-mark>[[mark]]</dfn>, of type boolean, readonly<dd><p>Whether it has one.\
            <dt><dfn id=own-all>[[all]]</dfn>, of type list&lt;<code>boolean</code>><dd><p>All of them.\
            <dt><dfn id=own-commands>[[commands]]</dfn>, of type list&lt;GPU command><dd><p>What it does.</dl>";
        let page = Standard::parse(page).expect("the page reads");
        let mut words = Vocabulary::default();
        words.add("a", &page.definitions());
        let one = |id: &str| {
            let held = of_definition(&page, &words, "a", id).expect("it is there");
            let language = Language { book: &book, vocabulary: &words, standard: "a", own: None };
            let kinds: Vec<String> = readings_of(language, &held.rest).iter().map(print::ty).collect();
            format!("{}.[[{}]]: {} | {}", held.of, held.field, kinds.join(" ∥ "), held.rest)
        };
        assert_eq!(one("own-mark"), "thing.[[mark]]: Boolean | , of type boolean, readonly");
        assert_eq!(one("own-all"), "thing.[[all]]: List of Boolean | , of type list<`boolean`>");
        assert_eq!(
            one("own-commands"),
            "thing.[[commands]]: List of GPU command | , of type list<GPU command>"
        );
    }

    /// spec 020 FR1, spec 004 FR25: whose a term is stands in its mark where no sentence is in front of the list, and one whose description is only a list of
    /// values is a term too. A slot that says nothing the reader knows is named, so that nobody takes the ones that were found for all there are.
    #[test]
    fn a_term_without_a_sentence_in_front_has_its_owner() {
        let page = "<h2 id=h>1. H</h2><p>Some words.<dl><dt><dfn id=own-all data-dfn-for=Bundle>[[all]]</dfn>, of type boolean<dd><p>All.\
            <dt><dfn id=own-state data-dfn-for=Bundle>[[state]]</dfn>, of type boolean<dd><dl><dt><dfn id=own-open>open</dfn><dd><p>It is open.</dl>\
            <dt><dfn id=own-other data-dfn-for=Bundle>[[other]]</dfn><dd><p>Another one.</dl>";
        let page = Standard::parse(page).expect("the page reads");
        let mut words = Vocabulary::default();
        words.add("a", &page.definitions());
        for id in ["own-all", "own-state", "own-other"] {
            words.give(&format!("a#{id}"), "x", Meaning::Member(id.trim_start_matches("own-").to_string()));
        }
        let of = |id: &str| {
            of_definition(&page, &words, "a", id)
                .map(|held| format!("{}.[[{}]] {}", held.of, held.field, held.rest))
        };
        assert_eq!(of("own-all").as_deref(), Some("Bundle.[[all]] , of type boolean"));
        assert_eq!(of("own-state").as_deref(), Some("Bundle.[[state]] , of type boolean"));
        let read = BTreeSet::from(["own-all".to_string()]);
        let left: Vec<String> = unread(&page, &read).into_iter().map(|(id, _)| id).collect();
        assert_eq!(left, ["own-state", "own-other"]);
    }
    /// spec 020 FR1: so are the points of a list that begin with their term, and what a point says is without the term.
    #[test]
    fn the_points_of_a_list_are_fields_of_what_introduces_it() {
        let page = "<h2 id=h>1. H</h2><p>A <dfn id=thing>thing</dfn> is a struct.<p>A <a href=#thing>thing</a> has an associated:\
            <ul><li><dfn id=own-name>name</dfn>: a string.<li><dfn id=own-mark>mark</dfn>: a boolean, initially false.</ul>";
        assert_eq!(
            found(page),
            [
                "thing.[[name]]: String | a string.",
                "thing.[[mark]]: Boolean default false | a boolean, initially false."
            ]
        );
    }

    /// spec 020 FR1: a point can say what one has, too, with what it is in parentheses.
    #[test]
    fn the_points_of_a_list_can_say_what_one_has() {
        let page = "<h2 id=h>1. H</h2><p>A <dfn id=thing>thing</dfn> consists of:\
            <ul><li>A <dfn id=own-name>name</dfn> (a string).<li>A <dfn id=own-mark>mark</dfn> (null or a string), initially null.</ul>";
        assert_eq!(
            found(page),
            [
                "thing.[[name]]: String | (a string).",
                "thing.[[mark]]:  | (null or a string), initially null."
            ]
        );
    }

    /// spec 020 FR1: a term or a point can say its type behind a comma, and the sentences about its first value with it (URL Pattern §2.1 and §1.2).
    #[test]
    fn a_type_can_stand_behind_a_comma() {
        let book = format!(
            "{BOOK}$t\n  , $t:type {{comma-bare}}\n$t default $v\n  , $t:type, initially $v:single. {{comma}}\n"
        );
        let book = Phrasebook::parse(&book).expect("the phrasebook reads");
        let page = "<h2 id=h>1. H</h2><p>A <dfn id=thing>thing</dfn> is a struct with the following items:<ul><li><dfn id=own-mark>mark</dfn>, a boolean</ul>\
            <p>A <a href=#thing>thing</a> has an associated <dfn id=own-name>name</dfn>, null or a string, initially null. It is what one sees.";
        let page = Standard::parse(page).expect("the page reads");
        let mut words = Vocabulary::default();
        words.add("a", &page.definitions());
        let one = |id: &str| {
            let held = of_definition(&page, &words, "a", id).expect("it is there");
            let language = Language { book: &book, vocabulary: &words, standard: "a", own: None };
            let kinds: Vec<String> = readings_of(language, &held.rest).iter().map(print::ty).collect();
            format!("{}.[[{}]]: {} | {}", held.of, held.field, kinds.join(" ∥ "), held.rest)
        };
        assert_eq!(one("own-mark"), "thing.[[mark]]: Boolean | , a boolean");
        assert_eq!(
            one("own-name"),
            "thing.[[name]]: (null | String) default null | , null or a string, initially null."
        );
    }

    /// spec 020 FR1: a sentence ends at a full stop, whatever letters and code are in front of it.
    #[test]
    fn what_is_said_ends_with_its_sentence() {
        for (rest, is) in [
            (
                " (a list). Unless stated otherwise it is « ». More.",
                " (a list). Unless stated otherwise it is « ».",
            ),
            (
                " (null or a box). It is null unless otherwise stated. More.",
                " (null or a box). It is null unless otherwise stated.",
            ),
            (" (null or a box). It is a box when it is open. More.", " (null or a box)"),
            (" (a string), initially `a. b`. More.", " (a string), initially `a. b`."),
            (" (a (small) set) of things.", " (a (small) set)"),
            (", which is a map, initially empty. More.", ", which is a map, initially empty."),
            (
                ", which is `a`, or `b. c`. Unless stated otherwise, it is `a`. More.",
                ", which is `a`, or `b. c`. Unless stated otherwise, it is `a`.",
            ),
        ] {
            assert_eq!(end_of_what_is_said(rest, 0).map(|end| &rest[..end]), Some(is));
        }
        assert_eq!(end_of_what_is_said(" is used below.", 0), None);
    }
}
