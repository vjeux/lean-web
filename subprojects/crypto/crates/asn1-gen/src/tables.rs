//! The tables and lists of the texts, and what they write in ASN.1 itself: associated types, useful types, classes and modules.

use anyhow::{Context as _, Result, bail, ensure};
use pdf_text::Document;
use pdf_text::document::Placed;

/// A table as Lean: its name there, the clause that has it, what it is, its type, and its rows, each as Lean.
pub struct Table {
    pub text: &'static str,
    pub name: &'static str,
    pub section: &'static str,
    pub about: &'static str,
    pub kind: &'static str,
    pub rows: Vec<String>,
}

/// A piece of ASN.1 that a clause has: its name in Lean and what it is.
pub struct Piece {
    pub text: &'static str,
    pub name: &'static str,
    pub section: &'static str,
    pub about: &'static str,
}

const fn piece(text: &'static str, name: &'static str, section: &'static str, about: &'static str) -> Piece {
    Piece { text, name, section, about }
}

/// The pieces of ASN.1 in the texts that everybody can use.
pub const PIECES: [Piece; 25] = [
    piece("x680", "associatedReal", "21.5", "The type whose values are the notation for numbers of REAL"),
    piece("x680", "associatedEmbeddedPdv", "36.5", "The type whose values are the notation for EMBEDDED PDV"),
    piece("x680", "associatedExternal", "37.5", "The type whose values are the notation for EXTERNAL"),
    piece("x680", "date", "38.4.1", "DATE as a subtype of TIME"),
    piece("x680", "timeOfDay", "38.4.2", "TIME-OF-DAY as a subtype of TIME"),
    piece("x680", "dateTime", "38.4.3", "DATE-TIME as a subtype of TIME"),
    piece("x680", "duration", "38.4.4", "DURATION as a subtype of TIME"),
    piece(
        "x680",
        "durationEquivalent",
        "38.4.4.2",
        "The type through which constraints reach the parts of a duration",
    ),
    piece(
        "x680",
        "numericStringNames",
        "41.3",
        "The object identifier, the resource identifier and the descriptor of NumericString",
    ),
    piece(
        "x680",
        "printableStringNames",
        "41.5",
        "The object identifier, the resource identifier and the descriptor of PrintableString",
    ),
    piece("x680", "characterModule", "42.1.1", "How the module of all characters begins"),
    piece("x680", "characterLevels", "42.1.4", "The three levels of the module of all characters"),
    piece(
        "x680",
        "associatedCharacterString",
        "44.5",
        "The type whose values are the notation for CHARACTER STRING",
    ),
    piece(
        "x680",
        "generalizedTime",
        "46.3",
        "GeneralizedTime by its tag and the strings that it consists of",
    ),
    piece("x680", "utcTime", "47.3", "UTCTime by its tag and the strings that it consists of"),
    piece(
        "x680",
        "objectDescriptor",
        "48.3",
        "ObjectDescriptor by its tag and the strings that it consists of",
    ),
    piece("x680", "definedTimeTypes", "B.2", "The module of the defined time types"),
    piece(
        "x680",
        "assignedValues",
        "D.1",
        "The object identifiers and resource identifiers that the text assigns, each by the clause that has it",
    ),
    piece(
        "x680",
        "objectIdentifiers",
        "D.2",
        "The module of the object identifiers that the texts on ASN.1 give",
    ),
    piece("x681", "typeIdentifier", "A.2", "The class TYPE-IDENTIFIER"),
    piece("x681", "abstractSyntax", "B.2", "The class ABSTRACT-SYNTAX"),
    piece("x681", "associatedInstanceOf", "C.7", "The type whose values are the notation for INSTANCE OF"),
    piece("x682", "constrainedInstanceOf", "A.2", "The same, when a table constrains it"),
    piece("x690", "encodedInstanceOf", "8.16.1", "The type by which values of INSTANCE OF are encoded"),
    piece("x690", "encodedExternal", "8.18.1", "The type by which values of EXTERNAL are encoded"),
];

fn lines<'a>(document: &'a Document, section: &str) -> Result<Vec<&'a Placed>> {
    let own = document.section(section).with_context(|| format!("there is no {section}"))?;
    Ok(own.blocks.iter().flat_map(|block| &block.lines).collect())
}

impl Piece {
    /// The lines in bold letters of size 9, and the comments between them. A name that a line breaks at a hyphen is whole again.
    pub fn read(&self, document: &Document) -> Result<String> {
        let mut out = String::new();
        for Placed { line, .. } in lines(document, self.section)? {
            let text = line.text();
            // Behind the definition of a type of strings there can be some of its values.
            let is_example = text.starts_with('"') && out.lines().count() == 1 && out.contains("::=");
            if (line.bold == 0 || line.size > 9.5) && !text.starts_with("--") || is_example {
                continue;
            }
            let is_broken = out.ends_with('-') && !out.ends_with("--");
            if !out.is_empty() && !is_broken {
                out.push('\n');
            }
            out.push_str(&text);
        }
        ensure!(!out.is_empty(), "{} {} has no ASN.1", self.text, self.section);
        Ok(out)
    }
}

/// The rows of a table: the cells of the lines behind its title that are not in its head.
fn rows(document: &Document, section: &str, title: &str) -> Result<Vec<Vec<String>>> {
    let mut found = Vec::new();
    let mut is_open = false;
    for Placed { line, .. } in lines(document, section)? {
        let text = line.text();
        if text.starts_with(title) {
            is_open = true;
        } else if is_open {
            // The head of a table is bold as a whole; a page that begins with the table again has its title again, too.
            let is_head = line.plain == 0 && line.is_bold && !line.is_fixed;
            if text.starts_with("NOTE")
                || line.size > 9.6 && !line.is_fixed && !line.cells.iter().any(|cell| cell.left > 180.0)
            {
                is_open = false;
            } else if !is_head {
                found.push(line.cells.iter().map(|cell| cell.text.trim().to_string()).collect());
            }
        }
    }
    ensure!(!found.is_empty(), "{section}: `{title}` has no rows");
    Ok(found)
}

fn string(text: &str) -> String {
    crate::lean::string(text)
}

/// A number, or two that are the ends of a range: `18-22`, `37-...`.
fn range(text: &str) -> Result<Vec<(u32, Option<u32>)>> {
    text.split(", ")
        .map(|part| {
            let (from, to) = part.split_once('-').unwrap_or((part, part));
            let to = if to == "..." { None } else { Some(to.parse().with_context(|| format!("`{text}`"))?) };
            Ok((from.parse().with_context(|| format!("`{text}`"))?, to))
        })
        .collect()
}

/// The types that a cell names, by their productions or by their own words, for the words of the texts may not be here: `BitStringType`, `DATE`.
fn types(cell: &str) -> Vec<String> {
    let cell = cell.trim_end_matches(" respectively").replace(" and ", ", ");
    cell.split(", ").map(type_of).collect()
}

fn type_of(own: &str) -> String {
    let own = own.trim_start_matches("The ").trim_end_matches(" types").trim_end_matches(" type");
    if !own.contains(' ') && own.chars().skip(1).any(|c| c.is_ascii_uppercase()) {
        return own.to_string();
    }
    match own {
        "Object descriptor" => return "ObjectDescriptor".into(),
        "Relative object identifier" => return "RelativeOIDType".into(),
        _ if own.starts_with("OID ") => return "IRIType".into(),
        _ if own.starts_with("Relative OID ") => return "RelativeIRIType".into(),
        _ => {}
    }
    let word = |word: &str| match word {
        "pdv" => "PDV".to_string(),
        "Bitstring" => "BitString".to_string(),
        "Octetstring" => "OctetString".to_string(),
        _ => word[..1].to_uppercase() + &word[1..],
    };
    own.split([' ', '-']).map(word).collect::<String>() + "Type"
}

fn universal(document: &Document) -> Result<Vec<String>> {
    let mut found = Vec::new();
    for row in rows(document, "8.6", "Table 1 ")? {
        let numbers = row[0].strip_prefix("UNIVERSAL ").with_context(|| format!("{row:?}"));
        let Ok(numbers) = numbers else { continue };
        let what = row.get(1).cloned().unwrap_or_default();
        // A number that is kept for something else has no type.
        let names = if what.starts_with("Reserved") { vec![] } else { types(&what) };
        let names: Vec<String> = names.iter().map(|name| string(name)).collect();
        for (from, to) in range(numbers)? {
            let to = to.map_or("none".to_string(), |to| format!("some {to}"));
            found.push(format!("({from}, {to}, [{}])", names.join(", ")));
        }
    }
    Ok(found)
}

fn characters(document: &Document) -> Result<Vec<String>> {
    let mut found = Vec::new();
    for row in rows(document, "11.1", "Table 2 ")? {
        ensure!(row.len() == 2, "{row:?}");
        let ends: Vec<&str> = row[0].split(" to ").collect();
        let one = |text: &str| -> Result<u32> {
            let mut all = text.chars();
            let own = all
                .next()
                .filter(|_| all.next().is_none())
                .with_context(|| format!("`{text}` is no character"))?;
            // The non-breaking hyphen is shown by a dash.
            Ok(if row[1].contains("NON-BREAKING HYPHEN") { 0x2011 } else { own as u32 })
        };
        found.push(format!("({}, {})", one(ends[0])?, one(ends[ends.len() - 1])?));
    }
    Ok(found)
}

/// The characters of a type of strings by their numbers, from one to another: `A, B, ... Z`, `+`, and the space, which stands there as a word.
fn of_strings(document: &Document, section: &str, title: &str) -> Result<Vec<String>> {
    let one = |row: &Vec<String>| {
        let cell = row.last().with_context(|| format!("{section}: a row has no cells"))?;
        let (first, last) = (cell.chars().next(), cell.chars().last());
        let (Some(first), Some(last)) = (first, last) else { anyhow::bail!("{row:?}") };
        let is_range = cell.contains(", ... ");
        ensure!(is_range || cell == "(space)" || cell.chars().count() == 1, "`{cell}` is no character");
        let (first, last) = if cell == "(space)" { (' ', ' ') } else { (first, last) };
        Ok(format!("({}, {})", first as u32, last as u32))
    };
    rows(document, section, title)?.iter().map(one).collect()
}

fn escapes(document: &Document) -> Result<Vec<String>> {
    let mut found = Vec::new();
    for row in rows(document, "12.15.5", "Table 3 ")? {
        for two in row.chunks(2) {
            let code = two[0].split(' ').next().unwrap_or_default();
            ensure!(two.len() == 2 && two[1].starts_with('<') && two[1].ends_with("/>"), "{row:?}");
            found.push((code.parse::<u32>().with_context(|| format!("{row:?}"))?, two[1].clone()));
        }
    }
    found.sort();
    Ok(found.iter().map(|(code, text)| format!("({code}, {})", string(text))).collect())
}

fn strings(document: &Document) -> Result<Vec<String>> {
    let mut found: Vec<(String, String, String)> = Vec::new();
    for row in rows(document, "41", "Table 8 ")? {
        if row.len() == 1 && !row[0].starts_with("a)") {
            if let Some(last) = found.last_mut().filter(|last| last.2.ends_with(',')) {
                last.2 = format!("{} {}", last.2, row[0]);
            }
        } else if row.len() > 2 {
            found.push((row[0].clone(), row[1].clone(), row[2].clone()));
        }
    }
    let one = |(names, tag, from): &(String, String, String)| {
        let (name, other) = names
            .split_once(" (")
            .map_or((names.as_str(), String::new()), |(a, b)| (a, b.trim_end_matches(')').into()));
        ensure!(tag.parse::<u32>().is_ok(), "`{tag}` is no number of a tag");
        let other = if other.is_empty() { "none".to_string() } else { format!("some {}", string(&other)) };
        // The numbers of registered sets; none in another table or clause, and nothing where all of them are allowed.
        let is_numbers = from.starts_with(|c: char| c.is_ascii_digit());
        let sets: Vec<&str> = from.split(" + ").next().unwrap_or_default().split(", ").collect();
        ensure!(!is_numbers || sets.iter().all(|set| set.parse::<u32>().is_ok()), "`{from}` in table 8");
        let sets = match (is_numbers, from.starts_with("All ")) {
            (true, _) => format!("some [{}]", sets.join(", ")),
            (_, true) => "none".to_string(),
            _ => "some []".to_string(),
        };
        let has = |what: &str| from.split(" + ").any(|one| one == what);
        Ok(format!("({}, {other}, {tag}, {sets}, {}, {})", string(name), has("SPACE"), has("DELETE")))
    };
    found.iter().map(one).collect()
}

/// Where the elements of subtypes can be used: the name of a type, and `Yes` or `No` for each kind.
fn applicable(document: &Document, section: &str, title: &str, count: usize) -> Result<Vec<String>> {
    let mut found: Vec<(String, Vec<bool>)> = Vec::new();
    let mut is_open = false;
    for Placed { line, .. } in lines(document, section)? {
        let text = line.text();
        if text.starts_with(title) {
            is_open = true;
            continue;
        }
        if !is_open || line.plain == 0 && line.is_bold {
            continue;
        }
        if line.size < 8.0 || text.starts_with("NOTE") {
            is_open = false;
            continue;
        }
        let words: Vec<&str> = text.split_whitespace().collect();
        let is_answer = |word: &&&str| word.starts_with("Yes") || **word == "No" || **word == "(Note)";
        let answers = words.iter().rev().take_while(|word| is_answer(word)).count();
        let name = words[..words.len() - answers].join(" ");
        if answers == 0 {
            let last = found.last_mut().with_context(|| format!("`{text}` belongs to no row"))?;
            last.0 = format!("{} {name}", last.0);
        } else {
            ensure!(answers == count, "`{text}` has {answers} answers, not {count}");
            found.push((name, words[words.len() - answers..].iter().map(|word| *word != "No").collect()));
        }
    }
    ensure!(!found.is_empty(), "{section}: `{title}` has no rows");
    let of = |(cell, answers): &(String, Vec<bool>)| {
        let answers: Vec<String> = answers.iter().map(bool::to_string).collect();
        let one = |name: &String| format!("({}, [{}])", string(name), answers.join(", "));
        types(cell).iter().map(one).collect::<Vec<_>>()
    };
    Ok(found.iter().flat_map(of).collect())
}

/// Which properties go with no setting of `Basic`: a setting beside each of them.
fn prohibited(document: &Document) -> Result<Vec<String>> {
    let mut found: Vec<(String, String)> = Vec::new();
    let mut is_open = false;
    for Placed { line, .. } in lines(document, "51.10.6")? {
        let cells: Vec<String> = line.cells.iter().map(|cell| cell.text.trim().to_string()).collect();
        if line.text().starts_with("Table 13 ") {
            is_open = true;
        } else if is_open && cells[0] != "Basic property setting" {
            if cells.len() == 2 {
                found.push((cells[0].clone(), cells[1].clone()));
            } else if let Some(last) = found.last_mut() {
                last.1 = format!("{} {}", last.1, cells[0]);
            }
        }
    }
    ensure!(found.len() == 5, "table 13 has {} rows", found.len());
    let of = |(setting, names): &(String, String)| {
        let names = names.split(", ").filter(|name| *name != "No restriction");
        names.map(|name| format!("({}, {})", string(setting), string(name))).collect::<Vec<_>>()
    };
    Ok(found.iter().flat_map(of).collect())
}

/// Table 1 of X.681: what the first part is, what the second, and the notation, where there is one.
fn from_objects(document: &Document) -> Result<Vec<String>> {
    let rows = rows(document, "15.5", "Table 1 ")?;
    ensure!(rows.len() == 14, "table 1 of X.681 has {} rows", rows.len());
    let mut found = Vec::new();
    for (index, row) in rows.iter().enumerate() {
        let (field, construct) = (&row[row.len() - 2], &row[row.len() - 1]);
        // The cells of the first column stand in the middle of seven rows each.
        let first = if index < 7 { "object" } else { "object set" };
        ensure!(row.len() == 2 || row[0] == first, "{row:?} is not about an {first}");
        let construct = construct.strip_prefix('"').and_then(|text| text.strip_suffix('"'));
        let construct = construct.map_or("none".to_string(), |text| format!("some {}", string(text)));
        let field = format!("{}Spec", type_of(field).trim_end_matches("Type"));
        found.push(format!("({}, {}, {construct})", index < 7, string(&field)));
    }
    Ok(found)
}

/// A list of words, each in a line or some in a row.
fn words(document: &Document, section: &str) -> Result<Vec<String>> {
    let is_word = |word: &str| {
        word.len() > 1 && word.starts_with(|c: char| c.is_ascii_uppercase()) && !word.contains(' ')
    };
    let mut found = Vec::new();
    for Placed { line, .. } in lines(document, section)? {
        if line.is_fixed && line.bold > 0 && line.cells.iter().all(|cell| is_word(cell.text.trim())) {
            found.extend(line.cells.iter().map(|cell| string(cell.text.trim())));
        }
    }
    ensure!(!found.is_empty(), "{section} has no words");
    found.sort();
    Ok(found)
}

/// The items of one character: `"{"`, and `"-" (HYPHEN-MINUS)`.
fn single(document: &Document) -> Result<Vec<String>> {
    let mut found = Vec::new();
    for Placed { line, .. } in lines(document, "12.37")? {
        let text = line.text();
        let mut all = text.chars();
        if let (Some('"'), Some(own), Some('"')) = (all.next(), all.next(), all.next()) {
            found.push(string(&own.to_string()));
        }
    }
    ensure!(found.len() == 21, "12.37 has {} items", found.len());
    Ok(found)
}

/// A name with another one, or with nothing where the cell only says where to look.
fn pairs(document: &Document, section: &str, title: &str) -> Result<Vec<String>> {
    let one = |row: &Vec<String>| {
        ensure!(row.len() == 2, "{row:?} has no two cells");
        let other =
            if row[1].contains(' ') { "none".to_string() } else { format!("some {}", string(&row[1])) };
        Ok(format!("({}, {other})", string(&row[0])))
    };
    rows(document, section, title)?.iter().map(one).collect()
}

/// The encoding references, each with the text of its instructions: `X.693`, or this one.
fn references(document: &Document) -> Result<Vec<String>> {
    let one = |row: &Vec<String>| {
        ensure!(row.len() == 2, "{row:?} has no two cells");
        let text = row[1].split(' ').find(|word| word.starts_with("X.")).unwrap_or("X.680");
        Ok(format!("({}, {})", string(&row[0]), string(text)))
    };
    rows(document, "E.2", "Table E.1 ")?.iter().map(one).collect()
}

/// A row of table 3 of X.690: a type, its set at G0, those at C0 (`false`) and C1 (`true`), the escape sequences that are assumed, and whether others are
/// allowed.
struct Sets {
    name: String,
    first: u32,
    controls: Vec<String>,
    escapes: Vec<String>,
    has_others: bool,
}

fn escape_use(document: &Document) -> Result<Vec<String>> {
    let mut found: Vec<Sets> = Vec::new();
    for row in rows(document, "8.23.5.2", "Table 3 ")? {
        let is_new = row.len() >= 5 && row[0].starts_with(|c: char| c.is_ascii_uppercase());
        if is_new {
            let first = row[1].parse().with_context(|| format!("{row:?}"))?;
            let has_others = row[row.len() - 1] == "Yes";
            found.push(Sets { name: row[0].clone(), first, controls: vec![], escapes: vec![], has_others });
        }
        let last = found.last_mut().with_context(|| format!("{row:?} belongs to no row"))?;
        for cell in row.iter().skip(if is_new { 2 } else { 0 }) {
            if let Some(number) = cell.strip_suffix(" (C0)").or(cell.strip_suffix(" (C1)")) {
                let number: u32 = number.parse().with_context(|| format!("{row:?}"))?;
                last.controls.push(format!("({number}, {})", cell.ends_with("(C1)")));
            } else if let Some(codes) = cell.strip_prefix("ESC ") {
                let code = |code: &str| {
                    let (column, row) = code.split_once('/').with_context(|| format!("`{cell}`"))?;
                    Ok((16 * column.parse::<u32>()? + row.parse::<u32>()?).to_string())
                };
                let codes = codes.split(' ').filter(|code| *code != "LS0").map(code);
                last.escapes.push(format!("[{}]", codes.collect::<Result<Vec<_>>>()?.join(", ")));
            } else {
                let is_known = ["None", "Yes", "No"].contains(&cell.as_str()) || cell.starts_with('(');
                ensure!(is_known, "`{cell}` in table 3 of X.690");
            }
        }
    }
    ensure!(found.len() == 8, "table 3 of X.690 has {} rows", found.len());
    let one = |own: &Sets| {
        let (controls, escapes) = (own.controls.join(", "), own.escapes.join(", "));
        format!("({}, {}, [{controls}], [{escapes}], {})", string(&own.name), own.first, own.has_others)
    };
    Ok(found.iter().map(one).collect())
}

/// Table 2 of X.690: an alternative of `identification`, and what of it is `direct-reference` and `indirect-reference`: a component, or nothing. One
/// with nothing for both can't be there.
fn identifications(document: &Document) -> Result<Vec<String>> {
    let rows = rows(document, "8.18.4", "Table 2 ")?;
    ensure!(rows.len() == 6 && rows.iter().all(|row| row.len() == 3), "table 2 of X.690 is {rows:?}");
    let is_name = |cell: &str| cell.chars().all(|c| c.is_ascii_lowercase() || c == '-');
    let part =
        |cell: &String| if is_name(cell) { format!("some {}", string(cell)) } else { "none".to_string() };
    Ok(rows
        .iter()
        .map(|row| format!("({}, {}, {})", string(&row[0]), part(&row[1]), part(&row[2])))
        .collect())
}

/// The words that can be no literals, since something else begins with them, as items.
pub fn words_that_begin(document: &Document) -> Result<Vec<String>> {
    Ok(words(document, "10.6")?.iter().map(|word| format!(".name {word}")).collect())
}

/// What names each set of rules, as items: an object identifier, a resource identifier and a description.
pub fn encoding_rules(document: &Document) -> Result<Vec<String>> {
    let one = |section: &str| {
        let all: Vec<String> = lines(document, section)?.iter().map(|own| own.line.text()).collect();
        let find = |is_it: fn(&str) -> bool| {
            let own = all.iter().map(|line| line.trim_end_matches('.')).find(|line| is_it(line));
            own.map(str::to_string).with_context(|| format!("{section} has no such line"))
        };
        let arcs = find(|line| line.starts_with('{'))?;
        let iri = find(|line| line.starts_with("\"/"))?;
        let description = find(|line| line.starts_with('"') && !line.starts_with("\"/"))?;
        let items = items(&format!("{arcs} {iri} {description}"))?.concat();
        Ok(format!("[{}]", items.join(", ")))
    };
    ["12.2", "12.3", "12.4"].into_iter().map(one).collect()
}

/// An item of the notation (X.680, 12), as it is read here and not by the Lean.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Item {
    Name(String),
    Number(String),
    Sign(String),
    Field(String),
    Quoted(String),
    Bits(String),
    Hex(String),
}

impl Item {
    /// The same in Lean.
    pub fn lean(&self) -> String {
        let (kind, text) = match self {
            Item::Name(own) => ("name", own),
            Item::Number(own) => ("number", own),
            Item::Sign(own) => ("sign", own),
            Item::Field(own) => ("field", own),
            Item::Quoted(own) => ("quoted", own),
            Item::Bits(own) => ("bits", own),
            Item::Hex(own) => ("hex", own),
        };
        format!(".{kind} {}", string(text))
    }

    /// The same as a text has it.
    pub fn written(&self) -> String {
        match self {
            Item::Name(own) | Item::Number(own) | Item::Sign(own) => own.clone(),
            Item::Field(own) => format!("&{own}"),
            Item::Quoted(own) => format!("\"{own}\""),
            Item::Bits(own) => format!("'{own}'B"),
            Item::Hex(own) => format!("'{own}'H"),
        }
    }
}

/// What a text writes in ASN.1, line by line, in Lean: its comments are gone, and a string in quotation marks says what is in it.
pub fn items(text: &str) -> Result<Vec<Vec<String>>> {
    let lean = |item: &Item| match item {
        Item::Quoted(own) => quoted(own),
        own => own.lean(),
    };
    Ok(items_of(text)?.iter().map(|line| line.iter().map(lean).collect()).collect())
}

/// The items of each line that has some.
pub fn items_of(text: &str) -> Result<Vec<Vec<Item>>> {
    const SIGNS: [&str; 5] = ["::=", "...", "..", "[[", "]]"];
    let mut found: Vec<Vec<Item>> = vec![vec![]];
    let mut rest = text;
    while let Some(first) = rest.chars().next() {
        let length = if first == '\n' {
            found.push(vec![]);
            1
        } else if first == ' ' {
            1
        } else if rest.starts_with("/*") {
            rest.find("*/").with_context(|| format!("a comment is open: `{rest}`"))? + 2
        } else if let Some(comment) = rest.strip_prefix("--") {
            // A comment ends with its line, or with two hyphens (X.680, 12.6.3).
            let line = comment.find('\n').unwrap_or(comment.len());
            2 + comment[..line].find("--").map_or(line, |end| end + 2)
        } else {
            let is_name = |c: char| c.is_ascii_alphanumeric() || c == '-';
            let (item, length) = if first == '"' {
                let end = rest[1..].find('"').with_context(|| format!("a string is open: `{rest}`"))?;
                (Item::Quoted(rest[1..=end].replace('\n', " ")), end + 2)
            } else if first == '\'' {
                // `'0110'B` and `'6E'H` (X.680, 12.10 and 12.12).
                let end = rest[1..].find('\'').with_context(|| format!("a string is open: `{rest}`"))? + 1;
                let digits: String = rest[1..end].split_whitespace().collect();
                let item = match rest[end + 1..].chars().next() {
                    Some('B') => Item::Bits(digits),
                    Some('H') => Item::Hex(digits),
                    other => bail!("a string with {other:?} behind it"),
                };
                (item, end + 2)
            } else if first == '&' {
                let end = rest[1..].find(|c| !is_name(c)).unwrap_or(rest.len() - 1);
                (Item::Field(rest[1..=end].to_string()), end + 1)
            } else if first.is_ascii_alphabetic() {
                let end = rest.find(|c| !is_name(c)).unwrap_or(rest.len());
                (Item::Name(rest[..end].to_string()), end)
            } else if first.is_ascii_digit() {
                let end = rest.find(|c: char| !c.is_ascii_digit()).unwrap_or(rest.len());
                (Item::Number(rest[..end].to_string()), end)
            } else {
                let sign = SIGNS
                    .into_iter()
                    .find(|sign| rest.starts_with(sign))
                    .unwrap_or(&rest[..first.len_utf8()]);
                (Item::Sign(sign.to_string()), sign.len())
            };
            found.last_mut().expect("there is a line").push(item);
            length
        };
        rest = &rest[length..];
    }
    found.retain(|line| !line.is_empty());
    Ok(found)
}

fn quoted(text: &str) -> String {
    let all = |parts: Vec<String>| parts.join(", ");
    if let Some(labels) = text.strip_prefix('/') {
        return format!(
            ".labels [{}]",
            all(labels.split('/').map(|own| format!("label {}", string(own))).collect())
        );
    }
    let settings: Option<Vec<(&str, &str)>> =
        text.split_whitespace().map(|own| own.split_once('=')).collect();
    match settings {
        Some(own) if !own.is_empty() => {
            let one =
                |(property, value): &(&str, &str)| format!("setting {} {}", string(property), string(value));
            format!(".settings [{}]", all(own.iter().map(one).collect()))
        }
        _ => format!(".quoted {}", string(text)),
    }
}

/// All tables of a text.
pub fn tables(name: &str, document: &Document) -> Result<Vec<Table>> {
    let table = |text, name, section, about, kind, rows: Result<Vec<String>>| {
        let rows = rows.with_context(|| format!("{text}, {section}: {about}"))?;
        Ok(Table { text, name, section, about, kind, rows })
    };
    match name {
        "x680" => [
            table("x680", "universalTags", "8.6", "Table 1: the numbers of the universal class, and the types that have them, or none", "Nat × Option Nat × List String", universal(document)),
            table("x680", "characters", "11.1", "Table 2: the characters of the notation, from one to another, by their numbers", "Nat × Nat", characters(document)),
            table("x680", "escapes", "12.15.5", "Table 3: what stands for a control character in an `xmlcstring`", "Nat × String", escapes(document)),
            table("x680", "xmlTypeNames", "12.36.5", "Table 4: the names of tags for the built-in types, by their productions; none where a type is to be looked at", "String × Option String", pairs(document, "12.36.5", "Table 4 ")),
            table("x680", "singleItems", "12.37", "The items of one character", "String", single(document)),
            table("x680", "reservedWords", "12.38", "The reserved words", "String", words(document, "12.38")),
            table("x680", "xmlLists", "26.5", "Table 5: which form a list of values has in XML, by the type of its members; none where a value or a type is to be looked at", "String × Option String", pairs(document, "26.5", "Table 5 ")),
            table("x680", "stringTypes", "41", "Table 8: the types of strings, each with another name, its tag, the numbers of its registered sets or none for all of them, and whether it has SPACE and DELETE beside them", "String × Option String × Nat × Option (List Nat) × Bool × Bool", strings(document)),
            table("x680", "numericCharacters", "41.2", "Table 9: the characters of NumericString, by their numbers", "Nat × Nat", of_strings(document, "41.2", "Table 9 ")),
            table("x680", "printableCharacters", "41.4", "Table 10: the characters of PrintableString, by their numbers", "Nat × Nat", of_strings(document, "41.4", "Table 10 ")),
            table("x680", "applicable", "51.1", "Table 11: for which types the elements of a subtype can be used: a value, a contained subtype, a range, a size, an alphabet, a type, inner types, a pattern", "String × List Bool", applicable(document, "51.1", "Table 11 ", 8)),
            table("x680", "applicableToTime", "51.1", "Table 12: the same for TIME: a value, a contained subtype, settings, a range of durations, of points, of recurrences, inner types", "String × List Bool", applicable(document, "51.1", "Table 12 ", 7)),
            table("x680", "prohibitedProperties", "51.10.6", "Table 13: a setting of `Basic`, and a property that cannot stand beside it", "String × String", prohibited(document)),
            table("x680", "encodingReferences", "E.2", "Table E.1: the encoding references, and the texts that have their instructions", "String × String", references(document)),
        ]
        .into_iter()
        .collect(),
        "x681" => [
            table("x681", "fromObjects", "15.5", "Table 1: what a name of one object, or of a set of them, and one of a field give together", "Bool × String × Option String", from_objects(document)),
        ]
        .into_iter()
        .collect(),
        "x690" => [
            table("x690", "identifications", "8.18.4", "Table 2: an alternative of `identification` in EXTERNAL, and what of it `direct-reference` and `indirect-reference` are, none for both where it cannot be there", "String × Option String × Option String", identifications(document)),
            table("x690", "escapeUse", "8.23.5.2", "Table 3: what a string of a type begins with: the number of its set at G0, those at C0 and at C1 (`true`), the escape sequences for them, and whether it can have others", "String × Nat × List (Nat × Bool) × List (List Nat) × Bool", escape_use(document)),
        ]
        .into_iter()
        .collect(),
        _ => Ok(Vec::new()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 003 FR14, spec 063 FR8: what a text writes in ASN.1 is written as its items, without its comments; a string that goes on in the next line has a space there.
    #[test]
    fn a_text_is_its_items() -> Result<()> {
        let written = "Lamp ::= CLASS -- by day -- {\n&Oil [0]..[[ 12 ]] -- by night\nSET \"Wick=3\nGlass=No\" \"/Harbour/Two\" \"red or green\" }";
        let lines = [
            r#".name "Lamp" .sign "::=" .name "CLASS" .sign "{""#,
            r#".field "Oil" .sign "[" .number "0" .sign "]" .sign ".." .sign "[[" .number "12" .sign "]]""#,
            r#".name "SET" .settings [setting "Wick" "3", setting "Glass" "No"] .labels [label "Harbour", label "Two"] .quoted "red or green" .sign "}""#,
        ];
        let found: Vec<String> = items(written)?.iter().map(|line| line.join(" ")).collect();
        assert_eq!(found, lines);
        assert!(items("Lamp \"open").is_err());
        Ok(())
    }

    /// spec 003 FR14, spec 063 FR8: a cell that names types says their productions, or the word that is the type's own.
    #[test]
    fn a_cell_names_productions() {
        for (cell, names) in [
            ("Boolean", &["BooleanType"][..]),
            ("Bit string", &["BitStringType"]),
            ("Bitstring type", &["BitStringType"]),
            ("Embedded-pdv", &["EmbeddedPDVType"]),
            ("open type", &["OpenType"]),
            ("The time type", &["TimeType"]),
            ("Set and Set-of types", &["SetType", "SetOfType"]),
            ("DATE, DATE-TIME respectively", &["DATE", "DATE-TIME"]),
            ("UTCTime", &["UTCTime"]),
        ] {
            assert_eq!(types(cell), names, "{cell}");
        }
    }
}
