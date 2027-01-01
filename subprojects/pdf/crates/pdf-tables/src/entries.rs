//! What a row of a table of entries says, in a form (spec 070 FR3): the key, the types of its value, whether it has to be there and since
//! which version, the values that it can have, and the one that it has when it is not there. What none of these forms has is prose, and is
//! counted.
//!
//! The forms are in `phrases.txt`, and what they give are terms of Lean.

use anyhow::{Context as _, Result, bail, ensure};

use crate::phrases::{Phrases, Reading};
use crate::text::{Cell, Form, Table};
use crate::words::{Word, number, print, words};

#[derive(Clone, Debug, Default)]
pub struct Entry {
    /// What the first column says: `.name "Type"`.
    pub key: String,
    pub kinds: String,
    pub needs: Vec<String>,
    /// The values that the text gives a meaning.
    pub values: Vec<String>,
    /// Whether it says that there are no others.
    pub is_closed: bool,
    /// What the elements of an array are, and how many.
    pub items: Option<String>,
    pub default: Option<String>,
    /// The tables and clauses that the text of the entry names.
    pub refers: Vec<Reference>,
    /// The sentences of which a form has read nothing or not all.
    pub prose: Vec<Vec<Word>>,
    /// Notes and examples, because of which nothing has to be.
    pub notes: Vec<Vec<Word>>,
    /// All words again, as the forms print them.
    pub printed: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Reference {
    Table(String),
    Clause(String),
}

impl Reference {
    /// The term of Lean.
    pub fn term(&self) -> String {
        match self {
            Reference::Table(number) => format!(".table \"{number}\""),
            Reference::Clause(number) => format!(".clause \"{number}\""),
        }
    }
}

/// What is below a table: rows of one cell, by their sentences.
pub fn below(table: &Table) -> Vec<Vec<Word>> {
    let cells = table.rows.iter().filter(|row| row.len() == 1).flatten();
    cells
        .flat_map(of_a_cell)
        .flat_map(|words| sentences(&words).into_iter().map(<[Word]>::to_vec).collect::<Vec<_>>())
        .collect()
}

/// The rows of a table of entries.
pub fn entries(table: &Table, phrases: &Phrases) -> Result<Vec<Entry>> {
    let of = |row: &Vec<Cell>| {
        let mut entry = entry(row, phrases).with_context(|| {
            format!("table {}, `{}`", table.number, row.first().map(Cell::text).unwrap_or_default())
        })?;
        let all: Vec<String> = row.iter().flat_map(of_a_cell).flatten().map(|word| word.text).collect();
        ensure!(
            entry.printed == all,
            "table {}, `{}`: the forms print something else",
            table.number,
            entry.key
        );
        if let Some(version) = table.since.as_ref().and_then(|version| version.split_once('.')) {
            entry.needs.push(format!(".since ⟨{}, {}⟩", version.0, version.1));
        }
        Ok(entry)
    };
    table.rows.iter().filter(|row| row.len() > 1).map(of).collect()
}

pub fn of_a_cell(cell: &Cell) -> Vec<Vec<Word>> {
    cell.paragraphs.iter().map(|paragraph| words(&paragraph.letters)).collect()
}

fn entry(row: &[Cell], phrases: &Phrases) -> Result<Entry> {
    let mut entry = Entry::default();
    // Two tables have a column more, with the words of another format that an entry stands for.
    let (row, more) = match row {
        [key, kinds, more, value] => (&[key, kinds, value], Some(more)),
        [key, kinds, value] => (&[key, kinds, value], None),
        _ => bail!("it has {} cells", row.len()),
    };
    for (cell, category) in row.iter().zip(["key-cell", "kinds"]) {
        let all = of_a_cell(cell).concat();
        let reading = phrases.whole(category, &all)?;
        let reading = reading.with_context(|| format!("no phrase of `{category}` has `{}`", print(&all)))?;
        if !reading.left.is_empty() {
            entry.prose.push(all);
        }
        entry.printed.extend(reading.words);
        *(if category == "kinds" { &mut entry.kinds } else { &mut entry.key }) = reading.term;
    }
    for words in more.map(of_a_cell).unwrap_or_default() {
        entry.printed.extend(words.iter().map(|word| word.text.clone()));
        entry.prose.push(words);
    }
    let mut defaults: Vec<(String, Vec<Word>)> = Vec::new();
    let mut is_note = false;
    let mut is_open = false;
    // The sentence before, which can say that all values come behind it.
    let mut lead: Vec<Word> = Vec::new();
    for (at, (paragraph, all)) in row[2].paragraphs.iter().zip(of_a_cell(row[2])).enumerate() {
        let mut rest = &all[..];
        if at == 0
            && let Some((inside, after)) = in_parentheses(rest)
        {
            entry.printed.push("(".to_string());
            for (i, part) in inside.split(|word| word.text == ";").enumerate() {
                if i > 0 {
                    entry.printed.push(";".to_string());
                }
                if !part.is_empty() {
                    let reading = phrases.whole("needs", part)?;
                    let reading =
                        reading.with_context(|| format!("no phrase of `needs` has `{}`", print(part)))?;
                    ensure!(
                        reading.left.is_empty(),
                        "`{}` says nothing of `{}`",
                        reading.term,
                        reading.left.join(" ")
                    );
                    entry.needs.push(reading.term);
                    entry.printed.extend(reading.words);
                }
            }
            entry.printed.push(")".to_string());
            entry.needs = with_what_is_otherwise(entry.needs)?;
            rest = after;
        }
        if rest.is_empty() {
            continue;
        }
        // What stands behind a note is a part of it when it is an item of a list.
        is_note =
            matches!(rest[0].text.as_str(), "NOTE" | "EXAMPLE") || is_note && paragraph.form == Form::Item;
        if is_note {
            entry.printed.extend(rest.iter().map(|word| word.text.clone()));
            entry.notes.push(rest.to_vec());
            continue;
        }
        for reference in references(rest) {
            if !entry.refers.contains(&reference) {
                entry.refers.push(reference);
            }
        }
        // What a dictionary has that is no table of its own stands in the cell, each entry with its key in bold.
        let is_inside = at > 0 && rest[0].is_bold && !rest[0].is_italic;
        let mut own = None;
        is_open |= phrases.beginning("variable", rest).len() == 1 && rest[0].is_italic;
        if at > 0
            && !is_inside
            && let Some(reading) = cases(rest, phrases, &entry.kinds)
        {
            if let Some(reading) = phrases.whole("lead-in", &lead)? {
                entry.is_closed = true;
                if reading.left.is_empty() {
                    entry.prose.pop_if(|last| *last == lead);
                }
            }
            rest = &rest[reading.length..];
            entry.printed.extend(reading.words);
            let terms: Vec<String> =
                reading.term.split(" | ").map(|term| as_kind(term, &entry.kinds)).collect();
            own = terms.first().filter(|_| terms.len() == 1).cloned();
            add(&mut entry.values, terms);
        }
        for (i, sentence) in sentences(rest).into_iter().enumerate() {
            lead = sentence.to_vec();
            is_open |= !phrases.beginning("opening", sentence).is_empty();
            let mut is_read = false;
            if at == 0 && i == 0 {
                let leads = phrases.beginning("leads", sentence).into_iter().map(|reading| reading.term);
                let new: Vec<String> = leads.take(1).filter(|term| !entry.needs.contains(term)).collect();
                entry.needs.extend(new);
                let found = phrases.beginning("shape", sentence);
                entry.items = found
                    .into_iter()
                    .max_by_key(|reading| (reading.length, reading.term.len()))
                    .map(|reading| reading.term);
            }
            if let Some(own) = own.as_ref()
                && phrases.whole("default-behind", sentence)?.is_some()
            {
                // Behind what the value means.
                let object = own.strip_prefix("{ object := ").and_then(|rest| rest.split([',', '}']).next());
                defaults.push((format!(".value {}", object.unwrap_or_default().trim()), sentence.to_vec()));
                is_read = true;
            } else if let Some(own) = own.as_ref()
                && let Some((inside, [])) = in_parentheses(sentence)
                && let Some(reading) = phrases.whole("needs", inside)?
                && let Some(version) =
                    reading.term.strip_prefix(".since ").filter(|_| reading.left.is_empty())
            {
                // The version of a value stands behind what it means.
                let with = own.replace(" }", &format!(", since := some {version} }}"));
                entry
                    .values
                    .iter_mut()
                    .filter(|value| *value == own)
                    .for_each(|value| value.clone_from(&with));
                is_read = true;
            } else if is_inside {
                // It is about the entry of that dictionary.
            } else if let Some(reading) = phrases.whole("absence", sentence)? {
                without(&mut entry.needs, reading.term);
            } else if let Some(reading) = phrases.whole("default", sentence)? {
                if !reading.left.is_empty() {
                    entry.prose.push(sentence.to_vec());
                }
                entry.printed.extend(reading.words);
                defaults.push((reading.term, sentence.to_vec()));
                continue;
            } else if let Some(reading) = valued(sentence, phrases) {
                let terms: Vec<String> =
                    reading.term.split(" | ").map(|term| as_kind(term, &entry.kinds)).collect();
                if terms.iter().all(|term| fits(term, &entry.kinds)) {
                    entry.printed.extend(reading.words);
                    add(&mut entry.values, terms);
                    entry.is_closed = true;
                    if !reading.left.is_empty() {
                        entry.prose.push(sentence.to_vec());
                    }
                    continue;
                }
            }
            entry.printed.extend(sentence.iter().map(|word| word.text.clone()));
            if !is_read {
                entry.prose.push(sentence.to_vec());
            }
        }
    }
    entry.is_closed &= !is_open;
    for (term, _) in &mut defaults {
        *term = as_kind(term, &entry.kinds);
    }
    // Two of them hold under different conditions, which are prose.
    match defaults.as_slice() {
        [(term, _)] => entry.default = Some(term.clone()),
        [] => {}
        all if all.iter().all(|(term, _)| *term == all[0].0) => entry.default = Some(all[0].0.clone()),
        all => entry.prose.extend(all.iter().map(|(_, sentence)| sentence.clone())),
    }
    Ok(entry)
}

/// `otherwise …` is about the condition before it, and what is for something only is not required of anything else.
fn with_what_is_otherwise(needs: Vec<String>) -> Result<Vec<String>> {
    let mut found: Vec<String> = Vec::new();
    // A reading can have several terms.
    for need in needs.iter().flat_map(|need| terms(need)) {
        let Some(what) = need.strip_prefix(".otherwise ") else {
            found.push(need);
            continue;
        };
        let condition = found.iter().rev().find_map(|need| {
            let (how, condition) = need.split_once(' ')?;
            let is_one = matches!(how, ".requiredIf" | ".optionalIf" | ".onlyIf" | ".mayBeRequired");
            is_one.then(|| (how == ".mayBeRequired", condition.to_string()))
        });
        let (is_in_the_text, condition) =
            condition.context("what is otherwise the case has no condition before it")?;
        if is_in_the_text {
            // Only a sentence of the entry says when it is.
            ensure!(what == ".optional", "nobody can say when an entry is {what}");
            found.push(what.to_string());
            continue;
        }
        let not = negated(&condition);
        found.push(match what {
            ".required" => format!(".requiredIf {not}"),
            ".optional" => format!(".optionalIf {not}"),
            ".absent" => format!(".absentIf {not}"),
            ".ignored" => format!(".onlyIf {condition}"),
            _ => bail!("nobody knows `{what}`"),
        });
    }
    let only = found.iter().find_map(|need| need.strip_prefix(".onlyIf ").map(str::to_string));
    if let Some(condition) = only {
        for need in found.iter_mut().filter(|need| *need == ".required") {
            *need = format!(".requiredIf {condition}");
        }
    }
    let mut found: Vec<String> = found.iter().map(|need| simplified(need)).collect();
    found.dedup();
    Ok(found)
}

/// What an entry asks for, with a sentence of its own that forbids it to some objects: it isn't asked of them either.
fn without(needs: &mut Vec<String>, absence: String) {
    let Some(condition) = absence.strip_prefix(".absentIf ").map(str::to_string) else { return };
    for need in needs.iter_mut().filter(|need| *need == ".required") {
        *need = simplified(&format!(".requiredIf {}", negated(&condition)));
    }
    needs.push(absence);
}

/// The opposite of a condition.
fn negated(condition: &str) -> String {
    let inside = condition.strip_prefix('(').and_then(|rest| rest.strip_suffix(')')).unwrap_or(condition);
    match inside.split_once(' ') {
        Some((".not", rest)) => rest.to_string(),
        Some((".has", key)) => format!("(.lacks {key})"),
        Some((".lacks", key)) => format!("(.has {key})"),
        _ => format!("(.not {condition})"),
    }
}

/// The same term without a negation of a negation.
fn simplified(term: &str) -> String {
    let Some(from) = term.find("(.not (") else { return term.to_string() };
    let inside = from + "(.not ".len();
    let mut depth = 0;
    let end = term[inside..].char_indices().find_map(|(at, c)| {
        depth += match c {
            '(' => 1,
            ')' => -1,
            _ => 0,
        };
        (depth == 0).then_some(inside + at + 1)
    });
    let Some(end) = end else { return term.to_string() };
    let condition = simplified(&term[inside..end]);
    format!("{}{}{}", &term[..from], negated(&condition), simplified(&term[end + 1..]))
}

/// Terms with commas between them, but those in parentheses.
pub fn terms(text: &str) -> Vec<String> {
    let mut found = vec![String::new()];
    let mut depth = 0;
    for c in text.chars() {
        match c {
            '(' | '[' | '{' | '⟨' => depth += 1,
            ')' | ']' | '}' | '⟩' => depth -= 1,
            ',' if depth == 0 => {
                found.push(String::new());
                continue;
            }
            _ => {}
        }
        if let Some(last) = found.last_mut() {
            last.push(c);
        }
    }
    found.into_iter().map(|term| term.trim().to_string()).filter(|term| !term.is_empty()).collect()
}

/// A value that is there with a version already needs no second place.
fn add(values: &mut Vec<String>, terms: Vec<String>) {
    let object = |term: &str| {
        term.split(", since")
            .next()
            .and_then(|term| term.split(", deprecated").next())
            .map(|term| term.trim_end_matches(" }").to_string())
    };
    for term in terms {
        if !values.iter().any(|own| object(own) == object(&term)) {
            values.push(term);
        }
    }
}

/// `( … ) …`: what is inside of the parentheses that a paragraph begins with, and what comes after them.
pub fn in_parentheses(all: &[Word]) -> Option<(&[Word], &[Word])> {
    let mut depth = 0;
    if all.first()?.text != "(" {
        return None;
    }
    for (at, word) in all.iter().enumerate() {
        match word.text.as_str() {
            "(" => depth += 1,
            ")" => depth -= 1,
            _ => {}
        }
        if depth == 0 {
            return Some((&all[1..at], &all[at + 1..]));
        }
    }
    None
}

/// The values that a paragraph begins with, each perhaps with its version. What is behind them says what they mean.
fn cases(all: &[Word], phrases: &Phrases, kinds: &str) -> Option<Reading> {
    let bullet = usize::from(matches!(all[0].text.as_str(), "•" | "-"));
    let first = all.get(bullet)?;
    let is_number = first.text.bytes().all(|b| b.is_ascii_digit());
    if !(first.is_italic || is_number && (kinds.contains(".integer") || kinds.contains(".number"))) {
        return None;
    }
    let mut reading =
        phrases.beginning("cases", &all[bullet..]).into_iter().max_by_key(|reading| reading.length)?;
    if bullet > 0 {
        reading.words.insert(0, all[0].text.clone());
        reading.length += 1;
    }
    // Several names are values only when nothing is behind them.
    let is_alone =
        all.get(reading.length).is_none_or(|word| word.text == "." && reading.length + 1 == all.len());
    if reading.term.contains(" | ") && !is_alone || !reading.term.split(" | ").all(|term| fits(term, kinds)) {
        return None;
    }
    if !phrases.beginning("variable", &all[bullet..]).is_empty() {
        return None;
    }
    // A word in italics that goes on is no name of a value.
    let next = all.get(reading.length);
    let goes_on =
        next.is_some_and(|word| word.is_italic && !matches!(word.text.as_str(), "(" | "." | "," | ":"));
    (!goes_on || is_number).then_some(reading)
}

/// How a sentence says which values there are: of several ways to read it the one that leaves the fewest words.
fn valued(sentence: &[Word], phrases: &Phrases) -> Option<Reading> {
    let all = phrases.every("valued", sentence);
    all.into_iter().max_by_key(|reading| (std::cmp::Reverse(reading.left.len()), reading.term.len()))
}

/// `true` and `1.2` among the values of an entry that is a name are names too, and a word is a string where the entry is one.
fn as_kind(term: &str, kinds: &str) -> String {
    let is_name = kinds.split(", ").all(|kind| kind == ".name");
    let is_string =
        kinds.split(", ").all(|kind| kind.to_lowercase().ends_with("string") && !kind.contains(' '));
    if let Some((before, name)) = term.split_once("(.name ").filter(|_| is_string)
        && let Some((name, after)) = name.split_once(')')
    {
        return format!("{before}(.string {name}.toUTF8){after}");
    }
    let word = [".boolean ", ".integer ", ".real "].iter().find_map(|kind| {
        let at = term.find(kind)?;
        let rest = &term[at + kind.len()..];
        Some((*kind, &rest[..rest.find([' ', ')', ','])?]))
    });
    match word.filter(|_| is_name) {
        Some((kind, word)) => term.replace(&format!("{kind}{word}"), &format!(".name \"{word}\"")),
        None => term.to_string(),
    }
}

/// Whether a value is of one of the types, or of that of the elements of an array.
fn fits(term: &str, kinds: &str) -> bool {
    let is = |kind: &str| kinds.contains(kind);
    let any = is(".any");
    match term {
        _ if term.contains("(.name ") => {
            is(".name")
                || any
                || kinds.split(", ").any(|kind| kind == ".array")
                || is("tring") && !is(".arrayOf")
        }
        _ if term.contains("(.integer ") => is(".integer") || is(".number") || any,
        _ if term.contains("(.real ") => is(".number") || any,
        _ if term.contains("(.boolean ") => is(".boolean") || any,
        _ if term.contains("(.string ") => is("tring") || any,
        _ => any || is(".array") && term.contains("(.array "),
    }
}

/// `"Table 29 — …"` and `7.7.2, "…"`.
pub fn references(all: &[Word]) -> Vec<Reference> {
    let text = |at: usize| all.get(at).map_or("", |word| word.text.as_str());
    let is_quote = |text: &str| matches!(text, "\"" | "“" | "”");
    let is_number = |text: &str| {
        let mut parts = text.split('.');
        let begins = parts.next().is_some_and(|part| {
            part.parse::<u32>().is_ok()
                || part.len() == 1 && part.starts_with(|c: char| c.is_ascii_uppercase())
        });
        text.contains('.') && begins && parts.all(|part| part.parse::<u32>().is_ok())
    };
    let mut found = Vec::new();
    for at in 0..all.len() {
        let number = text(at + 1).trim_end_matches(|c: char| c.is_ascii_lowercase());
        if text(at) == "Table" && (number.parse::<u32>().is_ok() || is_number(number)) {
            found.push(Reference::Table(text(at + 1).to_string()));
        } else if is_number(text(at))
            && (text(at + 1) == "," && is_quote(text(at + 2)) || is_quote(text(at + 1)))
            && (at == 0 || text(at - 1) != "PDF")
        {
            // `see 0.2.1 "…" in ISO/IEC 14492` is a clause of another text.
            let title = at + 2 + usize::from(text(at + 1) == ",");
            let end = (title..all.len()).find(|at| is_quote(text(*at))).unwrap_or(title);
            if !(text(end + 1) == "in" && text(end + 2).starts_with("ISO")) {
                found.push(Reference::Clause(text(at).to_string()));
            }
        }
    }
    found
}

/// The sentences of a paragraph: a full stop ends one when a word with a capital letter, or in another style, is behind it.
pub fn sentences(all: &[Word]) -> Vec<&[Word]> {
    let mut found = Vec::new();
    let mut from = 0;
    let mut depth = 0_i32;
    for (at, word) in all.iter().enumerate() {
        match word.text.as_str() {
            "(" => depth += 1,
            ")" => depth -= 1,
            _ => {}
        }
        // A whole sentence can be in parentheses.
        let is_end =
            depth <= 0 && (word.text == "." || word.text == ")" && at > 0 && all[at - 1].text == ".");
        let next = all.get(at + 1);
        let begins = next.is_none_or(|next| {
            next.is_apart
                && (next.text.starts_with(|c: char| !c.is_lowercase()) || next.is_italic || next.is_bold)
        });
        if is_end && begins {
            found.push(&all[from..=at]);
            from = at + 1;
        }
    }
    if from < all.len() {
        found.push(&all[from..]);
    }
    found
}

/// How one names a sentence whose words are not to be here.
pub fn said(words: &[Word]) -> String {
    format!("{:#010x}", number(words))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::text::Paragraph;
    use crate::words::tests::letters;

    /// A row of cells, each with its paragraphs.
    fn row(cells: &[&[&str]]) -> Vec<Cell> {
        let paragraph = |text: &&str| Paragraph { letters: letters(text), form: Form::Text };
        cells.iter().map(|cell| Cell { paragraphs: cell.iter().map(paragraph).collect() }).collect()
    }

    fn read(rows: Vec<Vec<Cell>>, since: Option<&str>) -> Result<Vec<Entry>> {
        let table = Table { number: "1".into(), rows, since: since.map(str::to_string), ..Table::default() };
        entries(&table, &Phrases::read(crate::made::PHRASES)?)
    }

    /// spec 070 FR3: what a row says in a form is a term, and every sentence that has none is there.
    #[test]
    fn a_row_is_read() {
        let value: [&str; 5] = [
            "(_Free; from 1.4 on_) What side it is. One of these:",
            "_Left_ on the one side",
            "_Right_ (_from 1.5 on_) on the other one",
            "Without it: _Left_.",
            "NOTE It says nothing of a third one (see \"Table 9 — Sides\").",
        ];
        let all = read(vec![row(&[&["*Side*"], &["name"], &value])], None).unwrap();
        let entry = &all[0];
        assert_eq!((entry.key.as_str(), entry.kinds.as_str()), (".name \"Side\"", ".name"));
        assert_eq!(entry.needs, [".optional", ".since ⟨1, 4⟩"]);
        assert_eq!(
            entry.values,
            ["{ object := (.name \"Left\") }", "{ object := (.name \"Right\"), since := some ⟨1, 5⟩ }"]
        );
        assert!(entry.is_closed);
        assert_eq!(entry.default.as_deref(), Some(".value (.name \"Left\")"));
        let prose: Vec<String> = entry.prose.iter().map(|sentence| print(sentence)).collect();
        assert_eq!(prose, ["What side it is.", "on the one side", "on the other one"]);
        assert_eq!((entry.notes.len(), entry.refers.len()), (1, 0));
    }

    /// spec 070 FR3: what is otherwise the case is about the condition before it, an array has a shape, and of two values that hold under
    /// different conditions none is taken.
    #[test]
    fn conditions_shapes_and_references() {
        let first = row(&[
            &["*A*"],
            &["array or name"],
            &[
                "(_Needed when there is B; and else of no use_) Seven numbers from 0.0 to 1.0 (see 7.8.3, \"Places\").",
            ],
        ]);
        let second = row(&[&["*B*"], &["integer"], &["(_Free_) A size. Without it: 1.", "Without it: 2."]]);
        let all = read(vec![first, second], Some("2.0")).unwrap();
        assert_eq!(all[0].needs, [".requiredIf (.has \"B\")", ".onlyIf (.has \"B\")", ".since ⟨2, 0⟩"]);
        assert_eq!(
            all[0].items.as_deref(),
            Some("{ kind := some .number, count := some 7, range := some (0.0, 1.0) }")
        );
        assert_eq!(all[0].refers, [Reference::Clause("7.8.3".into())]);
        assert_eq!((all[1].default.as_ref(), all[1].prose.len()), (None, 3));
    }

    /// spec 070 FR3: words that a term has no place for are not lost: the sentence stays one that is to be read. What holds only under a
    /// condition is not read as if it held always.
    #[test]
    fn what_a_term_does_not_say_is_left() {
        let of = |text: &str| {
            let words = format!("(_Free_) What it is. {text}");
            let mut all = read(vec![row(&[&["*A*"], &["name"], &[words.as_str()]])], None).unwrap();
            let entry = all.remove(0);
            let prose: Vec<String> = entry.prose[1..].iter().map(|sentence| print(sentence)).collect();
            (entry.values, entry.is_closed, entry.default, prose)
        };
        let name = |name: &str| format!("{{ object := (.name \"{name}\") }}");
        let default = "Without it: _Left_ (as in a book).";
        let read =
            (vec![], false, Some(".value (.name \"Left\")".to_string()), vec![default.replace('_', "")]);
        assert_eq!(of(default), read);
        let conditional = "Without it: _Left_, if there is B.";
        assert_eq!(of(conditional), (vec![], false, None, vec![conditional.replace('_', "")]));
        // The name of what the table is about says nothing more, and any other words do.
        assert_eq!(
            of("It is _Left_ for a left box or _Right_ for an outer right box."),
            (vec![name("Left"), name("Right")], true, None, vec![])
        );
        let default = "It is _Left_ for a usual day.";
        assert_eq!(of(default), (vec![], false, None, vec![default.replace('_', "")]));
        let meanings = "It is _Left_ (the inner side), or _Right_.";
        assert_eq!(
            of(meanings),
            (vec![name("Left"), name("Right")], true, None, vec![meanings.replace('_', "")])
        );
    }

    /// spec 070 FR3: values that a later version adds are in the list, and it has no end where the text lets others add some. The version of a
    /// value can stand behind what it means.
    #[test]
    fn values_come_later() {
        let of = |text: &str| {
            let words = format!("(_Free_) It is _Left_ or _Right_. {text}");
            let row = row(&[&["*A*"], &["name"], &[words.as_str()]]);
            let entry = read(vec![row], None).unwrap().remove(0);
            (entry.values, entry.is_closed)
        };
        let (left, right) = ("{ object := (.name \"Left\") }", "{ object := (.name \"Right\") }");
        let up = "{ object := (.name \"Up\"), since := some ⟨2, 0⟩ }";
        assert_eq!(
            of("From 2.0 on _Up_ is one too."),
            ([left, right, up].map(str::to_string).to_vec(), true)
        );
        assert_eq!(
            of("There can be others behind these."),
            ([left, right].map(str::to_string).to_vec(), false)
        );
        let value = ["(_Free_) One of these:", "_Left_ on the one side.", "_Up_ on top of it. (from 2.0 on)"];
        let entry = read(vec![row(&[&["*A*"], &["name"], &value])], None).unwrap().remove(0);
        assert_eq!(entry.values, [left, up]);
        let prose: Vec<String> = entry.prose.iter().map(|sentence| print(sentence)).collect();
        assert_eq!(prose, ["on the one side.", "on top of it."]);
    }

    /// spec 070 FR3: what is for something only is required of nothing else.
    #[test]
    fn what_is_for_some_is_required_of_them() {
        let of = |needs: &str| {
            let words = format!("({needs}) What it is.");
            read(vec![row(&[&["*A*"], &["name"], &[words.as_str()]])], None).unwrap().remove(0).needs
        };
        let choice = "(.fact .isChoiceField)";
        for needs in ["_Needed; just for lists_", "_just for lists; needed_"] {
            let mut found = of(needs);
            found.sort();
            assert_eq!(found, [format!(".onlyIf {choice}"), format!(".requiredIf {choice}")]);
        }
    }

    /// spec 070 FR3: an entry that has to be there, and that a sentence of its own forbids to some objects, has to be there in all others. The sentence stays, for
    /// other places say the same of it.
    #[test]
    fn some_objects_lack_what_others_need() {
        let needs = |own: &str, absence: &str| {
            let mut needs = vec![own.to_string(), ".indirect".to_string()];
            without(&mut needs, absence.to_string());
            needs.join(", ")
        };
        let template = ".absentIf (.is \"Type\" [x])";
        assert_eq!(
            needs(".required", template),
            format!(".requiredIf (.not (.is \"Type\" [x])), .indirect, {template}")
        );
        assert_eq!(
            needs(".required", ".absentIf (.not (.fact .b))"),
            ".requiredIf (.fact .b), .indirect, .absentIf (.not (.fact .b))"
        );
        assert_eq!(needs(".optional", template), format!(".optional, .indirect, {template}"));
    }

    /// spec 070 FR3: the first sentence of a cell can say that the value is a reference, and is still to be read. A later one says it of
    /// something else.
    #[test]
    fn a_reference_can_be_in_a_sentence() {
        let of = |text: &str| read(vec![row(&[&["*A*"], &["dictionary"], &[text]])], None).unwrap();
        let first = of("(_Free_) It leads to one of them.");
        assert_eq!(first[0].needs, [".optional", ".indirect"]);
        assert_eq!(first[0].prose.len(), 1);
        let later = of("(_Free_) A place. It leads to one of them.");
        assert_eq!(later[0].needs, [".optional"]);
        let twice = of("(_somewhere else; Free_) It leads to one of them.");
        assert_eq!(twice[0].needs, [".indirect", ".optional"]);
    }

    /// spec 070 FR3: a clause is named with its title behind it, and one of another text is none of this one.
    #[test]
    fn references_are_clauses_and_tables() {
        let of = |text: &str| references(&crate::words::words(&letters(text)));
        let clause = |number: &str| Reference::Clause(number.to_string());
        assert_eq!(of("see 7.8.3, \"Names\", and D.2 \"Letters\"."), [clause("7.8.3"), clause("D.2")]);
        assert_eq!(
            of("(see \"Table 12a — Keys\" and Table L.1)."),
            [Reference::Table("12a".into()), Reference::Table("L.1".into())]
        );
        assert_eq!(of("PDF 2.0 \"files\", 1.5 and 0.2.1 \"Symbols\" in ISO/IEC 14492"), []);
    }

    /// spec 070 FR3: words between the parentheses that nobody has read stop the reader, and a type that is none.
    #[test]
    fn what_is_not_read_stops() {
        let of =
            |kind: &'static str, value: &'static str| read(vec![row(&[&["*A*"], &[kind], &[value]])], None);
        assert!(of("name", "(_Free; on Sundays_) A day.").is_err());
        assert!(of("weekday", "(_Free_) A day.").is_err());
        assert!(of("name", "(_Free_) A day.").is_ok());
        assert!(read(vec![row(&[&["*A*"], &["name"]])], None).is_err());
    }

    /// spec 070 FR3: a negation of a negation is none.
    #[test]
    fn negations_are_short() {
        assert_eq!(simplified(".absentIf (.not (.not (.fact .isRoot)))"), ".absentIf (.fact .isRoot)");
        assert_eq!(
            simplified(".requiredIf (.and (.not (.has \"A\")) (.not (.fact .isLeaf)))"),
            ".requiredIf (.and (.lacks \"A\") (.not (.fact .isLeaf)))"
        );
        assert_eq!(terms(".a (.b 1, 2), .c [3, 4]"), [".a (.b 1, 2)", ".c [3, 4]"]);
    }
}
