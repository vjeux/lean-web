//! Pieces of Lean source: how generated definitions are laid out.

use std::collections::HashSet;
use std::fmt::Write as _;

/// The longest line of a generated file, where it can be broken.
const WIDTH: usize = 100;

/// A piece of Lean: a word, or a head with arguments.
#[derive(Clone, Debug, PartialEq)]
pub enum Code {
    Atom(String),
    /// `head a b`, in parentheses inside another one.
    Apply(String, Vec<Code>),
    /// `[a, b]`
    List(Vec<Code>),
    /// `{ a := x, b := y }`
    Fields(Vec<(&'static str, Code)>),
}

pub fn atom(text: impl Into<String>) -> Code {
    Code::Atom(text.into())
}

pub fn apply(head: &str, args: Vec<Code>) -> Code {
    if args.is_empty() { atom(head) } else { Code::Apply(head.to_string(), args) }
}

impl Code {
    /// The most items that a list in it has.
    fn longest(&self) -> usize {
        match self {
            Code::Atom(_) => 0,
            Code::Apply(_, args) => args.iter().map(Code::longest).max().unwrap_or(0),
            Code::List(items) => items.iter().map(Code::longest).max().unwrap_or(0).max(items.len()),
            Code::Fields(fields) => fields.iter().map(|(_, code)| code.longest()).max().unwrap_or(0),
        }
    }

    /// How many calls it has, in the whole of it.
    fn calls(&self) -> usize {
        match self {
            Code::Atom(_) => 0,
            Code::Apply(_, args) => 1 + args.iter().map(Code::calls).sum::<usize>(),
            Code::List(items) => items.iter().map(Code::calls).sum(),
            Code::Fields(fields) => fields.iter().map(|(_, code)| code.calls()).sum(),
        }
    }

    /// The code on one line.
    pub fn flat(&self, inside: bool) -> String {
        match self {
            Code::Atom(text) => text.clone(),
            Code::Apply(head, args) => {
                let args: Vec<String> = args.iter().map(|a| a.flat(true)).collect();
                let text = format!("{head} {}", args.join(" "));
                if inside { format!("({text})") } else { text }
            }
            Code::List(items) => {
                format!("[{}]", items.iter().map(|i| i.flat(false)).collect::<Vec<_>>().join(", "))
            }
            Code::Fields(fields) => {
                let fields: Vec<String> =
                    fields.iter().map(|(n, c)| format!("{n} := {}", c.flat(false))).collect();
                format!("{{ {} }}", fields.join(", "))
            }
        }
    }

    /// The code over as many lines as it needs, from column `indent`.
    pub fn write(&self, indent: usize, inside: bool, out: &mut String) {
        let flat = self.flat(inside);
        if indent + flat.chars().count() <= WIDTH {
            out.push_str(&flat);
            return;
        }
        let pad = " ".repeat(indent + 2);
        match self {
            Code::Atom(_) => out.push_str(&flat),
            Code::Apply(head, args) => {
                out.push_str(if inside { "(" } else { "" });
                out.push_str(head);
                for arg in args {
                    let short = arg.flat(true);
                    let line = out.rsplit('\n').next().unwrap_or("").chars().count();
                    if line + 1 + short.chars().count() <= WIDTH {
                        out.push(' ');
                        out.push_str(&short);
                    } else {
                        let _ = write!(out, "\n{pad}");
                        arg.write(indent + 2, true, out);
                    }
                }
                out.push_str(if inside { ")" } else { "" });
            }
            Code::List(items) => {
                out.push('[');
                for (i, item) in items.iter().enumerate() {
                    out.push_str(if i > 0 { "," } else { "" });
                    let _ = write!(out, "\n{pad}");
                    item.write(indent + 2, false, out);
                }
                out.push(']');
            }
            Code::Fields(fields) => {
                // Lean wants the fields under each other.
                let column = out.rsplit('\n').next().unwrap_or("").chars().count() + 2;
                let pad = " ".repeat(column);
                out.push_str("{ ");
                for (i, (name, code)) in fields.iter().enumerate() {
                    if i > 0 {
                        let _ = write!(out, "\n{pad}");
                    }
                    let _ = write!(out, "{name} := ");
                    code.write(column, false, out);
                    if i + 1 < fields.len() {
                        out.push(',');
                    }
                }
                out.push_str(" }");
            }
        }
    }
}

/// A name of the notation.
pub fn name(text: &str) -> Code {
    atom(format!("n%{}", quoted(text)))
}

/// A Lean string.
pub fn quoted(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            _ => out.push(c),
        }
    }
    out.push('"');
    out
}

/// What the generated modules call by its short name: an algorithm that is called the same would hide it.
const LEANS: &[&str] = &[
    "Alg",
    "Body",
    "EarlyCase",
    "EarlyRule",
    "Idl",
    "Intrinsic",
    "List",
    "Lit",
    "Missing",
    "Name",
    "NameMap",
    "Production",
    "Program",
    "PropertyDef",
    "Schema",
    "Sdo",
    "Unit",
];

/// The name of a definition.
pub fn definition(text: &str) -> String {
    match LEANS.contains(&text) {
        true => format!("«algorithm {text}»"),
        false => format!("«{text}»"),
    }
}

pub fn code_points(text: &str) -> Code {
    Code::List(text.chars().map(|c| atom(format!("0x{:X}", u32::from(c)))).collect())
}

pub fn boolean(b: bool) -> Code {
    atom(if b { "true" } else { "false" })
}

/// The generated module's name for a part: `sec-if-statement` is `IfStatement`. A name does not start with a digit:
/// `sec-402-well-known-intrinsic-objects` is `The402WellKnownIntrinsicObjects`. One that ends with `Test` is that of a module with
/// cases (spec 003 FR2), so `hit-test` is `HitTestSteps`.
pub fn module_of(id: &str) -> String {
    let words = id.strip_prefix("sec-").unwrap_or(id).split(['-', '.', '%', '/']).map(|word| {
        let mut chars = word.chars();
        chars.next().map_or(String::new(), |first| first.to_uppercase().chain(chars).collect())
    });
    let the =
        if id.trim_start_matches("sec-").starts_with(|c: char| c.is_ascii_digit()) { "The" } else { "" };
    let name: String = [the.to_string()].into_iter().chain(words).collect();
    if name.ends_with("Test") { name + "Steps" } else { name }
}

/// The path of a module beside those that are there. Where it has the name of one of them but for upper and lower case, it gets a `2`, since both would be one file on the disks of macOS
/// and Windows: `sec-iterator.zip` is `IteratorZip`, and `sec-iteratorzip` behind it is `Iteratorzip2`.
pub fn beside<'a>(mut others: impl Iterator<Item = &'a String>, path: String) -> String {
    let small = path.to_lowercase();
    if others.any(|other| *other != path && other.to_lowercase() == small) { path + "2" } else { path }
}

/// Names packed as the generated Lean packs them, to sort tables by: a longer name is a larger
/// number.
fn packed(text: &str) -> (usize, &[u8]) {
    (text.len(), text.as_bytes())
}

/// A balanced search tree over entries sorted by their packed names.
fn tree(entries: &[(String, Code)]) -> Code {
    match entries.len() {
        0 => atom(".leaf"),
        n => {
            let (key, value) = &entries[n / 2];
            apply(
                ".node",
                vec![name(key), value.clone(), tree(&entries[..n / 2]), tree(&entries[n / 2 + 1..])],
            )
        }
    }
}

/// A table: a `NameMap` over the entries.
pub fn table(mut entries: Vec<(String, Code)>) -> Code {
    entries.sort_by(|(a, _), (b, _)| packed(a).cmp(&packed(b)));
    tree(&entries)
}

/// The text of a generated module.
pub fn module(module: &Module, namespace: &str) -> String {
    let mut out = String::from("-- Generated by `cargo xtask gen` from spec-data/. Do not edit.\n");
    for import in &module.imports {
        let _ = writeln!(out, "import {import}");
    }
    let opened = if namespace.starts_with("Ecma.") { "Ecma.Notation" } else { "Ecma Ecma.Notation" };
    let (doc, body) =
        (&module.doc, module.definitions.iter().map(|(_, text)| text.as_str()).collect::<String>());
    let options: String = module.options.iter().map(|option| format!("\nset_option {option}\n")).collect();
    let _ = write!(
        out,
        "\n/-! {doc} -/\n\nnamespace {namespace}\n\nopen {opened}\n{options}{body}\nend {namespace}\n"
    );
    out
}

/// The definitions of a module, in order: their names and their texts.
pub type Definitions = Vec<(String, String)>;

/// A module: what it imports, what it is about, and its definitions.
#[derive(Clone, Debug, Default)]
pub struct Module {
    pub imports: Vec<String>,
    pub doc: String,
    /// Lean's options that hold in it: `maxRecDepth 100000`.
    pub options: Vec<String>,
    pub definitions: Definitions,
}

/// Whether the text of a definition uses one of these names.
pub fn mentions(text: &str, names: &HashSet<String>) -> bool {
    let mut rest = text;
    let mut after_dot = false;
    while let Some(first) = rest.chars().next() {
        let len = match first {
            // `n%"BoundNames"` is a number, not the definition.
            '"' => rest[1..].find('"').map_or(rest.len(), |end| end + 2),
            '«' => rest.find('»').map_or(rest.len(), |end| end + '»'.len_utf8()),
            c if c.is_alphabetic() || c == '_' => {
                rest.find(|c: char| !(c.is_alphanumeric() || c == '_')).unwrap_or(rest.len())
            }
            c => c.len_utf8(),
        };
        if !after_dot && len > 1 && names.contains(&rest[..len]) {
            return true;
        }
        after_dot = first == '.';
        rest = &rest[len..];
    }
    false
}

/// Whether a String of the code, `u%"…"`, has more than 16 code units. An escape counts with what it is written with. A piece of code can have several of
/// them, as the row of a table does.
fn has_a_long_text(code: &Code) -> bool {
    let is_long = |code: &str| {
        code.split("u%\"").skip(1).any(|text| {
            let end = text.match_indices('"').find(|(at, _)| !text[..*at].ends_with('\\'));
            text[..end.map_or(text.len(), |(at, _)| at)].encode_utf16().count() > 16
        })
    };
    match code {
        Code::Atom(text) => is_long(text),
        Code::Apply(head, args) => is_long(head) || args.iter().any(has_a_long_text),
        Code::List(items) => items.iter().any(has_a_long_text),
        Code::Fields(fields) => fields.iter().any(|(_, code)| has_a_long_text(code)),
    }
}

/// A definition, with a comment when `doc` is not empty.
pub fn define(name: &str, kind: &str, doc: &str, code: &Code, definitions: &mut Definitions) {
    let mut text = String::new();
    let out = &mut text;
    out.push('\n');
    if has_a_long_text(code) {
        // `u%` compares the bits of a String with a power of two, which is above the elaborator's usual limit for more than 16
        // code units.
        out.push_str("set_option exponentiation.threshold 16777216 in\n");
    }
    let is_long = |more: usize| code.longest() > more;
    if matches!(kind, "NameMap Idl.Missing" | "NameMap Intrinsic")
        || kind == "Alg" && is_long(32)
        || kind.starts_with("List ") && is_long(400)
        || kind == "NameMap Alg" && code.calls() > 1600
    {
        // Some thousand entries in one tree, or some hundred with their properties, an algorithm with very many steps, and a table with more rows than Lean goes down for one term: the names of characters are 2,231 (HTML §13.5).
        out.push_str("set_option maxRecDepth 100000 in\n");
    }
    if !doc.is_empty() {
        let _ = writeln!(out, "/-- {doc} -/");
    }
    let _ = write!(out, "def {name} : {kind} :=\n  ");
    code.write(2, false, out);
    out.push('\n');
    definitions.push((name.to_string(), text));
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 010 FR4, spec 020 FR1: Web IDL has an algorithm `Name`, and the tables of its generated module say `NameMap (List Name)`.
    #[test]
    fn an_algorithm_hides_no_type_of_the_generated_modules() {
        assert_eq!(definition("ToObject"), "«ToObject»");
        for name in LEANS {
            assert_eq!(definition(name), format!("«algorithm {name}»"));
        }
    }

    /// spec 010 FR4, spec 003 FR2: a module has the name of its clause, which doesn't begin with a digit and isn't that of a module with cases.
    #[test]
    fn a_module_has_the_name_of_its_clause() {
        for (id, expected) in [
            ("sec-if-statement", "IfStatement"),
            ("sec-Intl.Locale", "IntlLocale"),
            ("sec-%intlsegmentsprototype%-object", "IntlsegmentsprototypeObject"),
            ("sec-402-well-known-intrinsic-objects", "The402WellKnownIntrinsicObjects"),
            ("hit-test", "HitTestSteps"),
        ] {
            assert_eq!(module_of(id), expected);
        }
    }

    /// spec 003 FR1, FR8: no two modules are one file where a disk doesn't tell upper from lower case.
    #[test]
    fn modules_differ_in_more_than_their_case() {
        let mut paths = Vec::new();
        for id in ["sec-iterator.zip", "sec-iterator.zipkeyed", "sec-iteratorzip"] {
            paths.push(beside(paths.iter(), format!("Clauses/{}", module_of(id))));
        }
        assert_eq!(paths, ["Clauses/IteratorZip", "Clauses/IteratorZipkeyed", "Clauses/Iteratorzip2"]);
        // In another directory it's another file, and the very same name isn't for this to say.
        assert_eq!(beside(paths.iter(), "Next/Iteratorzip".to_string()), "Next/Iteratorzip");
        assert_eq!(beside(paths[..1].iter(), "Clauses/IteratorZip".to_string()), "Clauses/IteratorZip");
    }

    /// spec 010 FR5, spec 003 FR17: a definition with a String of more than 16 code units builds without a warning.
    #[test]
    fn long_texts_get_their_option() {
        let define = |text: &str| {
            let code =
                apply(".lit", vec![Code::List(vec![apply(".string", vec![atom(format!("u%\"{text}\""))])])]);
            let mut definitions = Definitions::new();
            super::define("x", "Expr", "", &code, &mut definitions);
            definitions.remove(0).1
        };
        assert!(!define("toLocaleLowerCas").contains("set_option"));
        assert!(
            define("toLocaleLowerCase")
                .starts_with("\nset_option exponentiation.threshold 16777216 in\ndef x : Expr")
        );
        // In one piece with others, as in the row of a table.
        let row = |a: &str, b: &str| {
            super::has_a_long_text(&atom(format!("(.string u%\"{a}\", .string u%\"{b}\")")))
        };
        assert!(
            row("mile", "mile-scandinavian")
                && row("mile-scandinavian", "mile")
                && row("one \\\"mile\\\" of them", "")
        );
        assert!(!row("fluid-ounce", "fluid-ounce") && !row("", "mile-scandinavia"));
    }
}
