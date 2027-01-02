//! What is read, as Lean.

use std::fmt::Write as _;

use anyhow::Result;

use crate::modules::{self, Printed};
use crate::productions::{Grammar, Symbol};
use crate::tables::{Item, Piece, Table, items, items_of};

/// A string of Lean.
pub fn string(text: &str) -> String {
    format!("\"{}\"", text.replace('\\', "\\\\").replace('"', "\\\""))
}

fn symbol(symbol: &Symbol) -> String {
    match symbol {
        Symbol::Name(name) => format!(".name {}", string(name)),
        Symbol::Sign(sign) => format!(".sign {}", string(sign)),
        Symbol::Word(word) => format!(".word {}", string(word)),
        Symbol::Near => ".near".to_string(),
        Symbol::Many(item, between) => format!(".many ({}) ({})", self::symbol(item), self::symbol(between)),
        Symbol::Some(item, between) => format!(".some ({}) ({})", self::symbol(item), self::symbol(between)),
        Symbol::Optional(item) => format!(".optional ({})", self::symbol(item)),
    }
}

/// The name of a production in Lean, where `Type` is a word of its own.
fn name(own: &str) -> String {
    if own == "Type" { "«Type»".to_string() } else { own.to_string() }
}

/// `X.680`, `RFC 5280`, `SEC 1`, as comments cite it.
fn cited(text: &str) -> String {
    match text {
        "sec2-1.0" => "SEC 2 version 1.0".to_string(),
        "etsi-en-319122-1" => "EN 319 122-1".to_string(),
        _ if text.starts_with("rfc") => format!("RFC {}", &text[3..]),
        _ if text.starts_with("sec") => format!("SEC {}", &text[3..]),
        _ if text.starts_with("pkcs") => format!("PKCS #{}", &text[4..]),
        _ => format!("X.{}", &text[1..]),
    }
}

/// A section of a text as comments cite it, with the errata that are read in it. One that is a letter needs the word before it, since a letter alone could be anything.
fn place(text: &str, section: &str, errata: &[u32]) -> String {
    let is_letter = section.len() == 1 && section.starts_with(|c: char| c.is_ascii_uppercase());
    let word = match is_letter {
        true if !may_be_here(text) => "annex ",
        true => "appendix ",
        false => "",
    };
    let errata: String = errata.iter().map(|number| format!(", erratum {number}")).collect();
    format!("{word}{section}{errata}")
}

/// The modules, by their names in the directory.
pub fn files(
    grammars: &[(&'static str, Grammar)],
    tables: &[Table],
    pieces: &[(&'static Piece, String)],
    words: &[String],
    rules: &[String],
    modules: &[Printed],
    printed: &[modules::Piece],
) -> Result<Vec<(String, String)>> {
    let mut files = vec![
        ("Asn1/Tables.lean".to_string(), of_tables(tables)),
        ("Asn1/Pieces.lean".to_string(), of_pieces(pieces, words, rules)?),
    ];
    for (text, grammar) in grammars {
        let cited = cited(text);
        let mut out = format!(
            "import Crypto.Asn1.Grammar\n\n/-!\n# The productions of {cited}\n\nWritten by `asn1-gen` from the text, each by its name (see {cited}). \
             Not a file to change.\n-/\n\nnamespace Crypto.Asn1.Gen.{}\n\n",
            cited.replace('.', "")
        );
        for own in &grammar.productions {
            let alternatives: Vec<String> = own
                .alternatives
                .iter()
                .map(|symbols| format!("[{}]", symbols.iter().map(symbol).collect::<Vec<_>>().join(", ")))
                .collect();
            let _ = write!(
                out,
                "/-- See {cited}, {}. -/\ndef {} : Production :=\n  ⟨{}, [\n    {}]⟩\n\n",
                own.section,
                name(&own.name),
                string(&own.name),
                alternatives.join(",\n    ")
            );
        }
        let names: Vec<String> = grammar.productions.iter().map(|own| name(&own.name)).collect();
        let _ = write!(
            out,
            "/-- All of them, in their order. -/\ndef productions : List Production := [\n  {}]\n\n",
            names.join(",\n  ")
        );
        let _ = writeln!(out, "end Crypto.Asn1.Gen.{}", cited.replace('.', ""));
        files.push((format!("Asn1/{}.lean", cited.replace('.', "")), out));
    }
    for of_text in modules.chunk_by(|one, other| one.text == other.text) {
        let name = file_name(&of_text[0].text);
        files.push((format!("Modules/{name}.lean"), of_modules(&name, of_text)?));
    }
    files.push(("Modules/All.lean".to_string(), all_modules(modules)));
    for of_text in printed.chunk_by(|one, other| one.text == other.text) {
        let name = file_name(&of_text[0].text);
        files.push((format!("Pieces/{name}.lean"), of_pieces_beside(&name, of_text)?));
    }
    files.push(("Pieces/All.lean".to_string(), all_pieces(printed)));
    Ok(files)
}

/// The module of Lean that has those of a text: `Rfc5280`, `X509`, `Sec1`, `En319122`.
fn file_name(text: &str) -> String {
    let text = text
        .strip_prefix("etsi-")
        .map_or(text.to_string(), |own| own.trim_end_matches("-1").replace('-', ""));
    let (first, rest) = text.split_at(1);
    format!("{}{}", first.to_uppercase(), rest.replace("-1.0", "V1"))
}

/// What a text prints of ASN.1, each of its paragraphs in a definition of its own, and all of them as one string: as it is printed, or of a text whose words may not be here
/// (spec 003 FR14) its items, without its comments and lines. Both are the same for who reads them by the grammar.
fn defined(
    text: &str,
    section: &str,
    place: &str,
    name: &str,
    written: &str,
    is_beside_others: bool,
) -> Result<String> {
    let see = if is_beside_others { "see " } else { "" };
    let comment = format!("/-- ({see}{}, {place}) -/\n", cited(text));
    let is_as_printed = may_be_here(text);
    let mut parts: Vec<String> = Vec::new();
    for paragraph in modules::paragraphs(text, written) {
        if is_as_printed {
            parts.push(string(&paragraph));
            continue;
        }
        // Lean reads no definition with thousands of items: at most two hundred in each, which are one behind the other.
        let mut own: Vec<(usize, Vec<String>)> = Vec::new();
        for line in items_of(&paragraph)? {
            let items = line.iter().map(|item| as_it_may_be_here(text, section, item).lean());
            let items = items.collect::<Vec<_>>().join(", ");
            match own.last_mut().filter(|(count, _)| count + line.len() <= 200) {
                Some((count, lines)) => {
                    *count += line.len();
                    lines.push(items);
                }
                None => own.push((line.len(), vec![items])),
            }
        }
        parts.extend(own.iter().map(|(_, lines)| format!("[\n  {}]", lines.join(",\n  "))));
    }
    if let ([only], true) = (&parts[..], is_as_printed) {
        return Ok(format!("{comment}def {name} : String := {only}\n\n"));
    }
    let kind = if is_as_printed { "String" } else { "List Asn1.Item" };
    let mut out = String::new();
    for (i, own) in parts.iter().enumerate() {
        let _ = write!(out, "{comment}def {name}.part{} : {kind} := {own}\n\n", i + 1);
    }
    let names: Vec<String> = (1..=parts.len()).map(|i| format!("{name}.part{i}")).collect();
    let groups: Vec<String> = names.chunks(50).map(|own| format!("[{}]", own.join(", "))).collect();
    let all = groups.join(" ++\n  ");
    let whole = match is_as_printed {
        true => format!("\"\\n\\n\".intercalate ({all})"),
        false => format!("Asn1.textOf ({all}).flatten"),
    };
    let _ = write!(out, "/-- All of it. -/\ndef {name} : String := {whole}\n\n");
    Ok(out)
}

/// Whether what a text prints may be here as it is printed: that of RFCs and of SEC may, and that of the ITU's texts about directories and of ETSI's may not.
fn may_be_here(text: &str) -> bool {
    !text.starts_with('x') && !text.starts_with("etsi")
}

/// An item of a module as it may be here (spec 003 FR14): of a text whose words may not be, a string of several words is a description in these words, and the section where it stands is there for it.
pub fn as_it_may_be_here(text: &str, section: &str, item: &Item) -> Item {
    match item {
        Item::Quoted(own) if !may_be_here(text) && own.contains(' ') => {
            Item::Quoted(format!("words of {}, {section}", cited(text)))
        }
        own => own.clone(),
    }
}

/// What the file of a text needs for that.
fn import_of(text: &str) -> &'static str {
    if may_be_here(text) { "" } else { "import Crypto.Asn1.Lexical\n\n" }
}

/// The modules of one text, each as a string.
fn of_modules(name: &str, modules: &[Printed]) -> Result<String> {
    let cited = cited(&modules[0].text);
    let mut out = format!(
        "{}/-!\n# The modules of {cited}\n\nWritten by `asn1-gen` from the text with its errata. Not a file to change.\n-/\n\nnamespace Crypto.Modules.{name}\n\n",
        import_of(&modules[0].text)
    );
    for own in modules {
        let place = place(&own.text, &own.section, &own.errata);
        out += &defined(&own.text, &own.section, &place, &own.lean(), &own.written, own.is_beside_others)?;
    }
    Ok(out + &format!("end Crypto.Modules.{name}\n"))
}

/// What the sections of one text print of assignments outside of a module, each as a string.
fn of_pieces_beside(name: &str, pieces: &[modules::Piece]) -> Result<String> {
    let cited = cited(&pieces[0].text);
    let mut out = format!(
        "{}/-!\n# What {cited} prints of ASN.1 beside what it says\n\nWritten by `asn1-gen` from the text with its errata. Not a file to change. The suite `crypto/modules` holds each to the module that has it.\n-/\n\nnamespace Crypto.Pieces.{name}\n\n",
        import_of(&pieces[0].text)
    );
    for (number, own) in modules::numbered(pieces) {
        let place = place(&own.text, &own.section, &own.errata);
        out +=
            &defined(&own.text, &own.section, &place, &own.lean(number), &own.written, own.is_beside_others)?;
    }
    Ok(out + &format!("end Crypto.Pieces.{name}\n"))
}

/// All of them in a list, each with its text and its section.
fn all_pieces(pieces: &[modules::Piece]) -> String {
    let mut names: Vec<String> = pieces.iter().map(|own| file_name(&own.text)).collect();
    names.dedup();
    let imports: Vec<String> =
        names.iter().map(|name| format!("import Crypto.Gen.Pieces.{name}\n")).collect();
    let one = |(number, own): &(usize, &modules::Piece)| {
        let name = file_name(&own.text);
        format!("({}, {}, {name}.{})", string(&own.text), string(&own.section), own.lean(*number))
    };
    format!(
        "{}\n/-!\n# What the texts print of ASN.1 beside what they say\n\nWritten by `asn1-gen`. Not a file to change.\n-/\n\nnamespace Crypto.Pieces\n\n/-- Each piece with its text and its section. -/\n\
         def all : List (String × String × String) := [\n  {}]\n\nend Crypto.Pieces\n",
        imports.concat(),
        modules::numbered(pieces).iter().map(one).collect::<Vec<_>>().join(",\n  ")
    )
}

/// All of them in a list, each with its text and whether it is in the notation of 1988.
fn all_modules(modules: &[Printed]) -> String {
    let mut names: Vec<String> = modules.iter().map(|own| file_name(&own.text)).collect();
    names.dedup();
    let imports: Vec<String> =
        names.iter().map(|name| format!("import Crypto.Gen.Modules.{name}\n")).collect();
    let one = |own: &Printed| {
        let name = file_name(&own.text);
        format!("({}, {}, {}, {name}.{})", string(&own.text), string(&own.name), own.is_old, own.lean())
    };
    format!(
        "{}\n/-!\n# The modules of all texts\n\nWritten by `asn1-gen`. Not a file to change.\n-/\n\nnamespace Crypto.Modules\n\n/-- Each module with its text and its name, and whether it is in the notation of 1988. -/\n\
         def all : List (String × String × Bool × String) := [\n  {}]\n\nend Crypto.Modules\n",
        imports.concat(),
        modules.iter().map(one).collect::<Vec<_>>().join(",\n  ")
    )
}

fn of_tables(tables: &[Table]) -> String {
    let mut out = String::from(
        "/-!\n# The tables and lists of X.680, X.681 and X.690\n\nWritten by `asn1-gen` from the texts: a cell is a name, a number, yes or no, or nothing. Not a file to change.\n-/\n\nnamespace Crypto.Asn1.Gen\n\n",
    );
    for Table { text, name, section, about, kind, rows } in tables {
        let cited = cited(text);
        let _ = write!(
            out,
            "/-- {about} (see {cited}, {section}). -/\ndef {name} : List ({kind}) := [\n  {}]\n\n",
            rows.join(",\n  ")
        );
    }
    out + "end Crypto.Asn1.Gen\n"
}

/// What the texts write in ASN.1, as items: their comments, and how their lines go, are the texts' own.
fn of_pieces(pieces: &[(&'static Piece, String)], words: &[String], rules: &[String]) -> Result<String> {
    let mut out = String::from(
        "import Crypto.Asn1.Lexical\n\n/-!\n# What the texts write in ASN.1 itself, for everybody to use\n\nWritten by `asn1-gen` from the texts, as items (see X.680, 12). \
         Not a file to change.\n-/\n\nnamespace Crypto.Asn1.Gen\n\n",
    );
    for (Piece { text, name, section, about }, written) in pieces {
        let cited = cited(text);
        let lines: Vec<String> = items(written)?.iter().map(|line| line.join(", ")).collect();
        let _ = write!(
            out,
            "/-- {about} (see {cited}, {section}). -/\ndef {name} : List Item := [\n  {}]\n\n",
            lines.join(",\n  ")
        );
    }
    let _ = write!(
        out,
        "/-- The words that cannot be literals, since something else begins with them (see X.681, 10.6). -/\ndef wordsThatBegin : List Item := [\n  {}]\n\n\
         /-- The names of BER, CER and DER: object identifier, resource identifier, description (see X.690, 12.2 to 12.4). -/\ndef encodingRules : List (List Item) := [\n  {}]\n\n",
        words.join(",\n  "),
        rules.join(",\n  ")
    );
    Ok(out + "end Crypto.Asn1.Gen\n")
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 003 FR14: the ITU's words stay out of what is generated, with their place in their stead; its names, and the words of an RFC, may be here.
    #[test]
    fn words_that_may_not_be_here_are_not() {
        let item =
            |text: &str, own: &str| as_it_may_be_here(text, "A", &Item::Quoted(own.to_string())).written();
        assert_eq!(item("x509", "a lid for each box"), "\"words of X.509, A\"");
        assert_eq!(item("x509", "lidOfBox"), "\"lidOfBox\"");
        assert_eq!(item("rfc5280", "a lid for each box"), "\"a lid for each box\"");
        assert_eq!(as_it_may_be_here("x509", "A", &Item::Name("a-lid".to_string())).written(), "a-lid");
    }
}
