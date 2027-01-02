//! The functions that the headers of C's library declare (spec 072 FR13), as Lean: the name of each, its type and its place, and no line of the text.

use std::fmt::Write as _;

use anyhow::{Result, ensure};

use crate::coverage::{paragraphs, passage};
use crate::text::Text;

/// A type as a declaration writes it.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Spelled {
    Name(String),
    Qualified(Vec<String>, Box<Spelled>),
    Pointer(Box<Spelled>),
    Array(Box<Spelled>),
    Function(Box<Spelled>, Vec<Spelled>, bool),
}

/// A function or an object that a header declares.
struct Declared {
    header: String,
    /// Its clause, its paragraph and its number among the sentences of that.
    place: (String, String, usize),
    /// The macro that has to be defined for it to be there.
    condition: String,
    name: String,
    of: Spelled,
}

/// Words that name a type by themselves, alone or with others of them.
const WORDS: [&str; 16] = [
    "void",
    "char",
    "short",
    "int",
    "long",
    "float",
    "double",
    "signed",
    "unsigned",
    "bool",
    "_Complex",
    "complex",
    "_Imaginary",
    "imaginary",
    "struct",
    "union",
];
const QUALIFIERS: [&str; 4] = ["const", "volatile", "restrict", "_Atomic"];
/// What can stand in front of a declaration and changes no type.
const AROUND: [&str; 4] = ["extern", "_Noreturn", "static", "noreturn"];

struct Reader<'a> {
    tokens: Vec<&'a str>,
    at: usize,
}

fn tokens(text: &str) -> Vec<&str> {
    let mut found = Vec::new();
    let mut rest = text.trim_start();
    while !rest.is_empty() {
        let is_word = |c: char| c.is_ascii_alphanumeric() || c == '_';
        let length = if rest.starts_with(is_word) {
            rest.find(|c| !is_word(c)).unwrap_or(rest.len())
        } else if rest.starts_with("...") {
            3
        } else {
            rest.chars().next().map_or(1, char::len_utf8)
        };
        found.push(&rest[..length]);
        rest = rest[length..].trim_start();
    }
    found
}

impl<'a> Reader<'a> {
    fn peek(&self) -> &'a str {
        self.tokens.get(self.at).copied().unwrap_or("")
    }

    fn take(&mut self, token: &str) -> bool {
        let is_there = self.peek() == token;
        self.at += usize::from(is_there);
        is_there
    }

    fn is_word(token: &str) -> bool {
        token.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
    }

    /// The type in front of a declarator.
    fn specifiers(&mut self) -> Option<Spelled> {
        let (mut words, mut qualifiers) = (Vec::new(), Vec::new());
        loop {
            let token = self.peek();
            let is_first = words.is_empty();
            if token == "[" && self.tokens.get(self.at + 1) == Some(&"[") {
                // An attribute in front changes no type here.
                while !self.take("]") {
                    self.at += 1;
                    if self.at >= self.tokens.len() {
                        return None;
                    }
                }
                self.take("]");
            } else if AROUND.contains(&token) {
                self.at += 1;
            } else if QUALIFIERS.contains(&token) {
                qualifiers.push(token.to_string());
                self.at += 1;
            } else if WORDS.contains(&token) {
                words.push(token.to_string());
                self.at += 1;
                if token == "struct" || token == "union" {
                    words.push(self.peek().to_string());
                    self.at += 1;
                }
            } else if Self::is_word(token) && is_first {
                words.push(token.to_string());
                self.at += 1;
            } else {
                break;
            }
        }
        if words.is_empty() {
            return None;
        }
        let of = Spelled::Name(words.join(" "));
        Some(if qualifiers.is_empty() { of } else { Spelled::Qualified(qualifiers, Box::new(of)) })
    }

    /// A declarator with the type that stands in front: its name, if it has one.
    fn declarator(&mut self, mut of: Spelled) -> Option<(String, Spelled)> {
        while self.take("*") {
            of = Spelled::Pointer(Box::new(of));
            let mut qualifiers = Vec::new();
            while QUALIFIERS.contains(&self.peek()) {
                qualifiers.push(self.peek().to_string());
                self.at += 1;
            }
            if !qualifiers.is_empty() {
                of = Spelled::Qualified(qualifiers, Box::new(of));
            }
        }
        if self.peek() == "(" && ["*", "("].contains(&self.tokens.get(self.at + 1).copied().unwrap_or("")) {
            // The type of what is in the parentheses stands behind them.
            self.at += 1;
            let start = self.at;
            let mut depth = 1;
            while depth > 0 {
                match self.peek() {
                    "(" => depth += 1,
                    ")" => depth -= 1,
                    "" => return None,
                    _ => {}
                }
                self.at += 1;
            }
            let of = self.behind(of)?;
            let end = self.at;
            self.at = start;
            let found = self.declarator(of)?;
            self.take(")");
            self.at = end;
            return Some(found);
        }
        let name = if Self::is_word(self.peek()) && self.peek() != "restrict" {
            let name = self.peek().to_string();
            self.at += 1;
            name
        } else {
            String::new()
        };
        let of = self.behind(of)?;
        Some((name, of))
    }

    /// The parameters or the brackets behind a name.
    fn behind(&mut self, of: Spelled) -> Option<Spelled> {
        if self.take("(") {
            let (mut parameters, mut is_variadic) = (Vec::new(), false);
            loop {
                if self.take("...") {
                    is_variadic = true;
                } else {
                    let own = self.specifiers()?;
                    parameters.push(self.declarator(own)?.1);
                }
                if self.take(")") {
                    break;
                }
                if !self.take(",") {
                    return None;
                }
            }
            if parameters == [Spelled::Name("void".into())] {
                parameters.clear();
            }
            return Some(Spelled::Function(Box::new(of), parameters, is_variadic));
        }
        if self.take("[") {
            while !self.take("]") {
                self.at += 1;
                if self.at >= self.tokens.len() {
                    return None;
                }
            }
            let of = self.behind(of)?;
            return Some(Spelled::Array(Box::new(of)));
        }
        Some(of)
    }
}

fn read(declaration: &str) -> Option<(String, Spelled)> {
    let own = declaration.trim_end_matches(';').trim_end();
    // An attribute at the end is one of the function's type, and changes nothing of that.
    let own = own.strip_suffix("]]").and_then(|rest| rest.rfind("[[").map(|at| &rest[..at])).unwrap_or(own);
    // A generic name stands for several functions.
    let own = own.replace("real-floating", "real_floating");
    let mut reader = Reader { tokens: tokens(&own), at: 0 };
    let of = reader.specifiers()?;
    let (name, of) = reader.declarator(of)?;
    let is_whole = reader.at == reader.tokens.len() && !name.is_empty();
    (is_whole && matches!(of, Spelled::Function(..))).then_some((name, of))
}

fn lean(of: &Spelled) -> String {
    let all = |own: &[Spelled]| own.iter().map(lean).collect::<Vec<_>>().join(", ");
    match of {
        Spelled::Name(name) => format!(".name \"{name}\""),
        Spelled::Qualified(words, of) => {
            let words: Vec<String> = words.iter().map(|word| format!("\"{word}\"")).collect();
            format!(".qualified [{}] ({})", words.join(", "), lean(of))
        }
        Spelled::Pointer(of) => format!(".pointer ({})", lean(of)),
        Spelled::Array(of) => format!(".array ({})", lean(of)),
        Spelled::Function(result, parameters, is_variadic) => {
            format!(".function ({}) [{}] {is_variadic}", lean(result), all(parameters))
        }
    }
}

/// Annex H gives further functions to headers in one piece for each group of them, with the header that they belong to said around it.
fn header_of_annex(clause: &str, name: &str) -> Option<&'static str> {
    match clause {
        "H.9" => Some("complex.h"),
        "H.11.3" => Some("math.h"),
        "H.12.2" => Some("stdlib.h"),
        "H.12.3" => Some(if name.starts_with("wcs") { "wchar.h" } else { "stdlib.h" }),
        _ => None,
    }
}

/// The declarations in such a piece. What stands behind `//` says for which widths one is there, which our Lean knows.
fn declarations(words: &str) -> Vec<(String, Spelled)> {
    let words =
        ["// M < N", "// M ≤ N"].iter().fold(words.to_string(), |words, comment| words.replace(comment, ""));
    words.split(';').filter_map(|one| read(one.trim())).collect()
}

/// What the synopses of the library have.
#[derive(Default)]
struct Synopses {
    functions: Vec<Declared>,
    /// The names of the lines that say of some functions in which header they are, and behind which macro.
    around: Vec<String>,
    /// The lines that are neither, which our own headers have to have in another way.
    others: Vec<(String, String)>,
}

fn synopses(text: &Text) -> Synopses {
    let Synopses { functions: mut found, mut around, mut others } = Synopses::default();
    for paragraph in paragraphs(text) {
        let clause = &paragraph.clause.label;
        let is_of_library = clause.starts_with("7.")
            || ["F.", "G.", "H.", "K."].iter().any(|annex| clause.starts_with(annex));
        if paragraph.clause.is_informative || !is_of_library {
            continue;
        }
        let passage = passage(&paragraph);
        let (mut header, mut condition) = (String::new(), String::new());
        let (before, mut lines) = (found.len(), Vec::new());
        for (number, (_, words)) in passage.parts().into_iter().enumerate() {
            let place = (clause.clone(), paragraph.name.clone(), number + 1);
            if ["#include <", "#ifdef ", "#endif"].iter().any(|front| words.starts_with(front)) {
                lines.push(format!("{}.{}/{}", place.0, place.1, place.2));
            }
            if header_of_annex(clause, "").is_some() {
                for (name, of) in declarations(words) {
                    let header = header_of_annex(clause, &name).unwrap_or_default().into();
                    found.push(Declared { header, place: place.clone(), condition: String::new(), name, of });
                }
                continue;
            }
            if passage
                .construct(passage.places_of_parts()[number].0)
                .is_none_or(|(_, waits)| waits != "a declaration")
            {
                continue;
            }
            if let Some(name) = words.strip_prefix("#include <").and_then(|rest| rest.strip_suffix('>')) {
                header = name.into();
            } else if let Some(name) = words.strip_prefix("#ifdef ") {
                condition = name.trim().into();
            } else if words.starts_with("#endif") {
                condition.clear();
            } else if let Some((name, of)) = read(words) {
                found.push(Declared {
                    header: header.clone(),
                    place,
                    condition: condition.clone(),
                    name,
                    of,
                });
            } else {
                others.push((format!("{}.{}/{}", place.0, place.1, place.2), words.to_string()));
            }
        }
        if found.len() > before {
            around.extend(lines);
        }
    }
    Synopses { functions: found, around, others }
}

/// The sentences that `IsoC.Headers.prototypes` has, each from its own line of a synopsis, by their names.
pub fn places(text: &Text) -> Vec<String> {
    let own = synopses(text);
    let of_functions =
        own.functions.iter().map(|own| format!("{}.{}/{}", own.place.0, own.place.1, own.place.2));
    of_functions.chain(own.around).collect()
}

/// What `headers` prints for who writes our own headers: the lines of the synopses that declare no function.
pub fn others(text: &Text) -> Vec<(String, String)> {
    synopses(text).others
}

/// `Headers.lean`.
pub fn file(text: &Text) -> Result<String> {
    let found = synopses(text).functions;
    ensure!(found.iter().all(|own| !own.header.is_empty()), "a function without a header");
    let mut out = String::from(
        "-- Generated by `cargo run -p c-cpp-texts -- gen` from iso9899. Don't edit it.\nimport IsoC.Headers.Spelled\n\n/-! The functions that the headers of C23 declare (clause 7 and its annexes), in the order of the text. -/\n\nnamespace IsoC.Headers\n\n",
    );
    let chunks: Vec<&[Declared]> = found.chunks(200).collect();
    for (number, chunk) in chunks.iter().enumerate() {
        writeln!(out, "private def part{number} : List Prototype := [")?;
        for (i, own) in chunk.iter().enumerate() {
            let (clause, paragraph, sentence) = &own.place;
            let paragraph = paragraph.trim_start_matches('p');
            let end = if i + 1 == chunk.len() { "]" } else { "," };
            writeln!(
                out,
                "  ⟨\"{}\", \"{}\", ⟨\"{clause}\", {}⟩, {sentence}, \"{}\", {}⟩{end}",
                own.header,
                own.condition,
                paragraph.trim_end_matches(|c: char| c.is_ascii_lowercase()),
                own.name,
                lean(&own.of)
            )?;
        }
        writeln!(out)?;
    }
    let parts: Vec<String> = (0..chunks.len()).map(|number| format!("part{number}")).collect();
    writeln!(
        out,
        "/-- Every function that the library declares. -/\ndef prototypes : List Prototype := {}\n\nend IsoC.Headers",
        parts.join(" ++ ")
    )?;
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 072 FR13: a declaration of a function is read as its name and its type.
    #[test]
    fn prototypes_are_read() {
        let (name, of) = read("void (*handle(int number, void (*own)(int)))(int);").unwrap();
        assert_eq!(name, "handle");
        let handler = ".pointer (.function (.name \"void\") [.name \"int\"] false)";
        assert_eq!(lean(&of), format!(".function ({handler}) [.name \"int\", {handler}] false"));
        let (name, of) =
            read("int print(char * restrict to, size_t room, const char * restrict how, ...);").unwrap();
        assert_eq!(name, "print");
        assert_eq!(
            lean(&of),
            ".function (.name \"int\") [.qualified [\"restrict\"] (.pointer (.name \"char\")), .name \"size_t\", .qualified [\"restrict\"] (.pointer (.qualified [\"const\"] (.name \"char\")))] true"
        );
        assert!(read("typedef typeof_unqual(nullptr) nullptr_t;").is_none());
    }
}
