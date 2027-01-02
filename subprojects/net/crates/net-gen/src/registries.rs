//! What the texts of HTTP and QUIC have in tables and lists, and what they show (spec 069 FR1, FR2, FR5 to FR9): the registries of methods,
//! status codes, fields, codings and directives, the codes of HTTP/2, HTTP/3 and QUIC, HPACK's two tables and QPACK's, and the fields, messages
//! and header blocks that are examples. Every word of a table is in what is generated, so that a change of it is seen.

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::pages::Paragraph;
use rfc_text::phrases::in_one_line;
use rfc_text::reading::Reading;
use rfc_text::tables::{Boxed, Lined};

use crate::lean::{Files, comment, module};
use crate::packets::items;

/// What a column of a table has.
#[derive(Clone, Copy)]
enum Of {
    Text,
    Number,
    /// `0x0a`.
    Code,
    /// `0x0a`, or `0x02-0x03`: the first number and the last one.
    Codes,
    /// `yes` or `no`.
    Bool,
    /// `[Welch]` or `15.2.1`: where the text says more.
    Place,
}

use Of::{Bool, Code, Codes, Number, Place, Text};

/// A table in a box: where it stands, its first row, what is in its columns, and the list that it becomes.
struct Table {
    text: &'static str,
    section: &'static str,
    head: &'static [&'static str],
    of: &'static [Of],
    module: &'static str,
    name: &'static str,
    about: &'static str,
}

const HTTP: &str = "Registries/Http";
const HTTP2: &str = "Registries/Http2";
const HPACK: &str = "Registries/Hpack";
const TLS: &str = "Registries/Tls";
const TLS12: &str = "Registries/Tls12";
const QUIC: &str = "Registries/Quic";
const HTTP3: &str = "Registries/Http3";
const QPACK: &str = "Registries/Qpack";

/// The modules, each with its namespace and what it has.
const MODULES: [(&str, &str, &str); 8] = [
    (
        HTTP,
        "Net.Http.Registry",
        "What the RFCs of HTTP register: methods, status codes, fields, codings and directives.",
    ),
    (
        HTTP2,
        "Net.Http2",
        "The codes of HTTP/2: errors, settings, and the cipher suites that it prohibits (RFC 9113).",
    ),
    (HPACK, "Net.Hpack", "The two tables of HPACK (RFC 7541, A and B)."),
    (
        TLS,
        "Net.Tls13",
        "In which messages of TLS 1.3 each extension may stand (RFC 9846, 4.3), and its groups over finite fields (RFC 7919).",
    ),
    (
        TLS12,
        "Net.Tls12.Registry",
        "The cipher suites of TLS 1.2, with their ciphers and their MACs (RFC 5246, C).",
    ),
    (
        QUIC,
        "Net.Quic",
        "The codes of QUIC version 1: its errors and transport parameters, and its types of streams, packets and frames (RFC 9000).",
    ),
    (
        HTTP3,
        "Net.Http3",
        "The codes of HTTP/3: errors and settings, and the streams on which each frame can be (RFC 9114).",
    ),
    (QPACK, "Net.Qpack", "QPACK's static table, its settings and its errors (RFC 9204)."),
];

const FIELDS: &[&str] = &["Field Name", "Status", "Section", "Comments"];
const NAMED: &[&str] = &["Name", "Description", "Section"];

const TABLES: [Table; 20] = [
    Table {
        text: "rfc9846",
        section: "4.3",
        head: &["Extension", "TLS 1.3"],
        of: &[Text, Text],
        module: TLS,
        name: "extensionPlaces",
        about: "The extensions with their references, and the messages in which each may stand.",
    },
    Table {
        text: "rfc9110",
        section: "9.1",
        head: &["Method Name", "Description", "Section"],
        of: &[Text, Text, Place],
        module: HTTP,
        name: "standardMethods",
        about: "The methods, with what each is for and where it is defined.",
    },
    Table {
        text: "rfc9110",
        section: "15.3.1",
        head: &["Request Method", "Response content is a representation of:"],
        of: &[Text, Text],
        module: HTTP,
        name: "contentOfOk",
        about: "What the content of a response 200 is, by the method of its request.",
    },
    Table {
        text: "rfc9110",
        section: "18.2",
        head: &["Method", "Safe", "Idempotent", "Section"],
        of: &[Text, Bool, Bool, Place],
        module: HTTP,
        name: "methods",
        about: "The methods: whether each is safe, whether it is idempotent, and where it is defined.",
    },
    Table {
        text: "rfc9110",
        section: "18.3",
        head: &["Value", "Description", "Section"],
        of: &[Number, Text, Place],
        module: HTTP,
        name: "statusCodes",
        about: "The status codes, with their descriptions and where each is defined.",
    },
    Table {
        text: "rfc9110",
        section: "18.4",
        head: FIELDS,
        of: &[Text, Text, Place, Text],
        module: HTTP,
        name: "fields",
        about: "The fields of HTTP: whether each is still to be used, and where it is defined.",
    },
    Table {
        text: "rfc9110",
        section: "18.6",
        head: NAMED,
        of: &[Text, Text, Place],
        module: HTTP,
        name: "contentCodings",
        about: "The content codings.",
    },
    Table {
        text: "rfc9110",
        section: "18.7",
        head: &["Range Unit Name", "Description", "Section"],
        of: &[Text, Text, Place],
        module: HTTP,
        name: "rangeUnits",
        about: "The units of ranges.",
    },
    Table {
        text: "rfc9111",
        section: "8.1",
        head: FIELDS,
        of: &[Text, Text, Place, Text],
        module: HTTP,
        name: "cachingFields",
        about: "The fields of caches.",
    },
    Table {
        text: "rfc9111",
        section: "8.2",
        head: &["Cache Directive", "Section"],
        of: &[Text, Place],
        module: HTTP,
        name: "cacheDirectives",
        about: "The directives of `Cache-Control`, with where each is defined: for requests in 5.2.1, for responses in 5.2.2.",
    },
    Table {
        text: "rfc9112",
        section: "12.1",
        head: FIELDS,
        of: &[Text, Text, Place, Text],
        module: HTTP,
        name: "http1Fields",
        about: "The fields of HTTP/1.1.",
    },
    Table {
        text: "rfc9112",
        section: "12.3",
        head: NAMED,
        of: &[Text, Text, Place],
        module: HTTP,
        name: "transferCodings",
        about: "The transfer codings.",
    },
    Table {
        text: "rfc9112",
        section: "12.4",
        head: &["Protocol", "Identification Sequence", "Reference"],
        of: &[Text, Text, Place],
        module: HTTP,
        name: "protocolIds",
        about: "The name of HTTP/1.1 in a handshake of TLS.",
    },
    Table {
        text: "rfc9218",
        section: "16",
        head: &["Name", "Description", "Reference"],
        of: &[Text, Text, Place],
        module: HTTP,
        name: "priorityParameters",
        about: "The parameters of a priority.",
    },
    Table {
        text: "rfc9651",
        section: "5",
        head: &["Field Name", "Structured Type"],
        of: &[Text, Text],
        module: HTTP,
        name: "structuredTypes",
        about: "The fields that are structured, with their types.",
    },
    Table {
        text: "rfc9000",
        section: "2.1",
        head: &["Bits", "Stream Type"],
        of: &[Code, Text],
        module: QUIC,
        name: "streamTypes",
        about: "The types of streams, by the two least significant bits of an ID.",
    },
    Table {
        text: "rfc9000",
        section: "3.4",
        head: &["Sending Part", "Receiving Part", "Composite State"],
        of: &[Text, Text, Text],
        module: QUIC,
        name: "compositeStates",
        about: "What HTTP/2 would call the state of a bidirectional stream, by the states of its two parts.",
    },
    Table {
        text: "rfc9000",
        section: "12.4",
        head: &["Type Value", "Frame Type Name", "Definition", "Pkts", "Spec"],
        of: &[Codes, Text, Place, Text, Text],
        module: QUIC,
        name: "frameTypes",
        about: "The types of frames: the first and the last number, the name, where the frame is defined, the packets that it can be in, and the \
                rules about it.",
    },
    Table {
        text: "rfc9000",
        section: "17.2",
        head: &["Type", "Name", "Section"],
        of: &[Code, Text, Place],
        module: QUIC,
        name: "packetTypes",
        about: "The types of packets with a long header.",
    },
    Table {
        text: "rfc9114",
        section: "7",
        head: &["Frame", "Control Stream", "Request Stream", "Push Stream", "Section"],
        of: &[Text, Text, Text, Text, Place],
        module: HTTP3,
        name: "framePlaces",
        about: "The frames, and the streams on which each can be.",
    },
];

/// The codes of HTTP/2, HTTP/3 and QUIC, by the text and the section, each with the module and the namespace that they go to. They stand in
/// lists, `NAME (0x00):`, or as an entry of a registry.
const CODES: [(&str, &str, &str, &str, &str); 9] = [
    ("rfc9113", "7", HTTP2, "ErrorCode", "The code of an error."),
    ("rfc9113", "6.5.2", HTTP2, "SettingId", "The identifier of a setting."),
    ("rfc9218", "16", HTTP2, "SettingId", "The identifier of a setting."),
    ("rfc8441", "9.1", HTTP2, "SettingId", "The identifier of a setting."),
    ("rfc9000", "20.1", QUIC, "ErrorCode", "The code of an error."),
    ("rfc9114", "8.1", HTTP3, "ErrorCode", "The code of an error."),
    ("rfc9114", "7.2.4.1", HTTP3, "SettingId", "The identifier of a setting."),
    ("rfc9204", "5", QPACK, "SettingId", "The identifier of a setting."),
    ("rfc9204", "6", QPACK, "ErrorCode", "The code of an error."),
];

/// The texts whose examples are fields and messages.
const SHOWS: [&str; 7] = ["rfc9110", "rfc9111", "rfc9112", "rfc5861", "rfc8246", "rfc9213", "rfc9218"];

/// Every text that is read here.
pub const SOURCES: [&str; 17] = [
    "rfc9110", "rfc9111", "rfc9112", "rfc5861", "rfc8246", "rfc9213", "rfc9218", "rfc9651", "rfc7541",
    "rfc9113", "rfc8441", "rfc9846", "rfc7919", "rfc5246", "rfc9000", "rfc9114", "rfc9204",
];

/// The names that begin the examples of fields.
const SHOWN_FIELDS: [&str; 38] = [
    "Accept",
    "Accept-Charset",
    "Accept-Encoding",
    "Accept-Language",
    "Accept-Ranges",
    "Age",
    "Allow",
    "CDN-Cache-Control",
    "Cache-Control",
    "Connection",
    "Content-Encoding",
    "Content-Language",
    "Content-Length",
    "Content-Location",
    "Content-Range",
    "Content-Type",
    "Date",
    "ETag",
    "Example-Field",
    "Expires",
    "From",
    "If-Match",
    "If-Modified-Since",
    "If-None-Match",
    "If-Range",
    "If-Unmodified-Since",
    "Last-Modified",
    "Location",
    "Range",
    "Referer",
    "Retry-After",
    "Server",
    "TE",
    "Transfer-Encoding",
    "User-Agent",
    "Vary",
    "Via",
    "WWW-Authenticate",
];

/// A definition of a module, as Lean.
struct Definition {
    module: &'static str,
    lean: String,
}

/// What a text has.
pub struct Said {
    text: &'static str,
    definitions: Vec<Definition>,
    /// The fields and the messages that it shows, each with its section.
    fields: Vec<(String, String, String)>,
    messages: Vec<(String, String)>,
    blocks: Vec<Block>,
    exchanges: Vec<Piece>,
}

/// A piece of the exchange that is QPACK's example, and the encoder's dynamic table behind it.
struct Piece {
    section: String,
    /// The stream on which it goes.
    stream: String,
    bytes: String,
    /// The entries, each with its absolute index, how many sections wait for it, its name and its value.
    table: Vec<(u64, u64, String, String)>,
    /// How many entries the decoder has acknowledged of those that are there.
    known: usize,
    size: u64,
    /// How the text explains it.
    shown: Vec<String>,
}

/// A header block that is an example of HPACK.
struct Block {
    section: String,
    fields: Vec<(String, String)>,
    bytes: String,
    table: Vec<(u64, String, String)>,
    size: Option<u64>,
    is_empty: bool,
    /// How the text explains it.
    process: Vec<String>,
}

/// A string of Lean.
pub fn quoted(own: &str) -> String {
    format!("\"{}\"", own.replace('\\', "\\\\").replace('"', "\\\"").replace("\r\n", "\\r\\n"))
}

fn place(text: &str, section: &str) -> String {
    format!("RFC {}, {section}", text.trim_start_matches("rfc"))
}

/// Rows in brackets.
fn listed(rows: &[String]) -> String {
    format!("[\n  {}]", rows.join(",\n  "))
}

impl Table {
    fn read(&self, text: &mut Reading) -> Result<Definition> {
        let rows = rows(text, self.section, self.head)?;
        let cell = |(cell, of): (&String, &Of)| -> Result<String> {
            Ok(match of {
                Text | Place => quoted(cell),
                Number => cell.parse::<u64>().with_context(|| format!("`{cell}` is no number"))?.to_string(),
                Code => format!("{:#04x}", hexadecimal(cell)?),
                Codes => {
                    let (first, last) = range(cell)?;
                    format!("{first:#04x}, {last:#04x}")
                }
                Bool => match cell.as_str() {
                    "yes" => "true".to_string(),
                    "no" => "false".to_string(),
                    _ => bail!("`{cell}` is neither yes nor no"),
                },
            })
        };
        let rows = rows.iter().map(|row| {
            let cells = row.iter().zip(self.of).map(cell).collect::<Result<Vec<_>>>()?;
            Ok(format!("({})", cells.join(", ")))
        });
        let rows: Vec<String> = rows.collect::<Result<_>>()?;
        let types = self.of.iter().map(|of| match of {
            Text | Place => "String",
            Number | Code => "Nat",
            Codes => "Nat × Nat",
            Bool => "Bool",
        });
        let types: Vec<&str> = types.collect();
        let about = comment(&format!("{} ({})", self.about, place(self.text, self.section)), 0);
        let lean =
            format!("\n{about}def {} : List ({}) := {}\n", self.name, types.join(" × "), listed(&rows));
        Ok(Definition { module: self.module, lean })
    }
}

/// The numbers of the paragraphs of a section that are meant.
fn places(text: &Reading, name: &str, is_it: impl Fn(&Paragraph) -> bool) -> Result<Vec<usize>> {
    let own = text.sections().iter().find(|one| one.name == name).with_context(|| format!("no §{name}"))?;
    Ok(own.paragraphs.iter().enumerate().filter(|(_, one)| is_it(one)).map(|(i, _)| i).collect())
}

/// The rows of the table in a box that has this first row. One has a line between its rows, or none; then every line is a row, unless one
/// has nothing in its first cell, or nothing but that, and goes on with the line before it.
fn rows(text: &mut Reading, name: &str, head: &[&str]) -> Result<Vec<Vec<String>>> {
    let read = |paragraph: &Paragraph| {
        let is_whole = |row: &Vec<String>| !row[0].is_empty() && row[1..].iter().any(|cell| !cell.is_empty());
        let lined = Lined::read(paragraph).ok().filter(|table| table.rows.iter().all(is_whole));
        let lined = lined.map(|table| (table.head, table.rows));
        lined.or_else(|| Boxed::read(paragraph).ok().map(|table| (table.head, table.rows)))
    };
    let own = places(text, name, |one| read(one).is_some_and(|(first, _)| first == head))?;
    ensure!(own.len() == 1, "§{name} has {} tables with the first row {head:?}", own.len());
    let paragraph = text.example_at(&format!("§{name}"), own[0])?;
    Ok(read(&paragraph).context("it was one")?.1)
}

/// `0x0a`.
fn hexadecimal(own: &str) -> Result<u64> {
    let digits = own.strip_prefix("0x").with_context(|| format!("`{own}` is no number of sixteen digits"))?;
    u64::from_str_radix(digits, 16).with_context(|| format!("`{own}` is no number"))
}

/// `0x0a`, and `0x02-0x03` with its last number.
fn range(own: &str) -> Result<(u64, u64)> {
    let (first, last) = own.split_once('-').unwrap_or((own, own));
    Ok((hexadecimal(first)?, hexadecimal(last)?))
}

/// What a text registers: a code, what it is the code of, `Name` or `Frame Type`, and the lines behind these.
struct Registered {
    code: u64,
    what: String,
    name: String,
    others: Vec<String>,
}

/// The lines behind the code and the name of an entry of a registry, in their order.
const ENTRY: [&str; 3] = ["Initial Value", "Reference", "Specification"];

/// The types of frames that a text registers in this form, or for HTTP/3 in another one, whose structures have them (`packets`).
const FRAMES: [(&str, u64, &str); 1] = [("rfc9218", 0x10, "PRIORITY_UPDATE")];
const HTTP3_FRAMES: [(&str, [&str; 6]); 1] = [(
    "rfc9218",
    [
        "Value: 0xF0700-0xF0701",
        "Frame Type: PRIORITY_UPDATE",
        "Status: permanent",
        "Reference: This document",
        "Change Controller: IETF",
        "Contact: ietf-http-wg@w3.org",
    ],
)];

/// The lines with single spaces, without those that are empty.
fn in_words(lines: &[String]) -> Vec<String> {
    let words = lines.iter().map(|line| line.split_whitespace().collect::<Vec<_>>().join(" "));
    words.filter(|line| !line.is_empty()).collect()
}

/// An entry of a registry: `Code:  0x9`, `Name:  …` and the others, each line once and in this order.
fn registered(lines: &[String]) -> Result<Registered> {
    let all = in_words(lines);
    let split: Vec<(&str, &str)> = all
        .iter()
        .map(|line| line.split_once(": ").with_context(|| format!("`{line}`")))
        .collect::<Result<_>>()?;
    let [("Code", code), (what @ ("Name" | "Frame Type"), name), others @ ..] = &split[..] else {
        bail!("it does not begin with a code and a name");
    };
    let places: Option<Vec<usize>> =
        others.iter().map(|(key, _)| ENTRY.iter().position(|one| one == key)).collect();
    let places = places.context("a line that no other entry has")?;
    ensure!(places.is_sorted_by(|a, b| a < b), "its lines stand twice or in another order");
    let reference = others.iter().find(|(key, _)| *key != "Initial Value").context("no reference")?;
    ensure!(reference.1 == "This document", "it refers to {}", reference.1);
    let others = others.iter().map(|(key, value)| format!("{key}: {value}")).collect();
    Ok(Registered { code: hexadecimal(code)?, what: what.to_string(), name: name.to_string(), others })
}

/// The codes of a section: a paragraph `NAME (0x01):  What it means.` for each, or one with `Code:  0x9` and `Name:  …`.
fn codes(
    text: &mut Reading,
    name: &'static str,
    section: &str,
    (module, of): (&'static str, &str),
    about: &str,
) -> Result<Vec<Definition>> {
    let is_entry =
        |line: &String| ["Code: ", "Value: ", "Frame Type: "].iter().any(|key| line.trim().starts_with(key));
    let is_code = |one: &Paragraph| one.lines[0].contains(" (0x") || one.lines.iter().any(is_entry);
    let mut found = Vec::new();
    for i in places(text, section, is_code)? {
        let own = text.sections().iter().find(|one| one.name == section).context("no such section")?;
        let first = own.paragraphs[i].lines[0].trim().to_string();
        let (code, value, says) = if let Some((code, rest)) = first.split_once(" (0x") {
            let is_name = code.chars().all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_');
            let Some((value, _)) = rest.split_once("):").filter(|_| is_name) else { continue };
            let paragraph = text.example_at(&format!("§{section}"), i)?.text();
            let says = paragraph.split_whitespace().collect::<Vec<_>>().join(" ");
            let says = says.split_once("): ").context("a code says what it means")?.1.to_string();
            (code.to_string(), range(&format!("0x{value}"))?, says)
        } else if own.paragraphs[i].lines.iter().any(is_entry) {
            let lines = text.example_at(&format!("§{section}"), i)?.lines;
            if HTTP3_FRAMES.iter().any(|(of, all)| *of == name && in_words(&lines) == all) {
                continue;
            }
            let entry = registered(&lines).with_context(|| format!("the entry `{first}`"))?;
            if entry.what != "Name" {
                ensure!(
                    FRAMES.contains(&(name, entry.code, &entry.name)),
                    "`{first}` is no type of a frame that is known"
                );
                continue;
            }
            (entry.name, (entry.code, entry.code), entry.others.join("; "))
        } else {
            continue;
        };
        let short = code.strip_prefix("SETTINGS_").filter(|_| of == "SettingId").unwrap_or(&code);
        // What a list says of a code is all there, with its name.
        let is_listed = module != HTTP2;
        let about = match is_listed {
            true => format!(
                "{about} \"{} {says}\" ({})",
                &first[..=first.find("):").unwrap_or(0) + 1],
                place(name, section)
            ),
            false => format!("{about} `{code}`: \"{says}\" (see {})", place(name, section)),
        };
        let about = comment(&about, 0);
        let lean = match value {
            (value, last) if value == last => format!("\n{about}def {of}.{short} : Nat := 0x{value:02x}\n"),
            (from, last) => {
                format!("\n{about}def {of}.{short} : Nat × Nat := (0x{from:02x}, 0x{last:02x})\n")
            }
        };
        found.push(Definition { module, lean });
    }
    ensure!(!found.is_empty(), "§{section} has no codes");
    Ok(found)
}

/// The transport parameters of QUIC, each with its number and the first sentence about it: what an endpoint does with one is not here.
fn parameters(text: &Reading) -> Result<Vec<Definition>> {
    let own = text.sections().iter().find(|one| one.name == "18.2").context("no §18.2")?;
    let mut found = Vec::new();
    for paragraph in &own.paragraphs {
        let (line, _) = in_one_line(std::slice::from_ref(paragraph));
        let Some((head, words)) = items::read(line.trim()) else { continue };
        let Some((name, number)) =
            head.split_once(" (").and_then(|(name, own)| Some((name, own.strip_suffix(')')?)))
        else {
            continue;
        };
        let value = hexadecimal(number)?;
        let about =
            comment(&format!("The identifier of a transport parameter. \"{words}\" (RFC 9000, 18.2)"), 0);
        found.push(Definition {
            module: QUIC,
            lean: format!("\n{about}def ParameterId.{name} : Nat := {value:#04x}\n"),
        });
    }
    ensure!(found.len() == 17, "§18.2 has {} parameters", found.len());
    Ok(found)
}

/// The cipher suites that HTTP/2 prohibits.
fn suites(text: &mut Reading) -> Result<Definition> {
    let mut names = Vec::new();
    for i in places(text, "A", |one| one.lines[0].trim_start().starts_with("*  TLS_"))? {
        for line in text.example_at("§A", i)?.lines {
            let name = line.trim().strip_prefix("*  ").context("an item of the list")?;
            ensure!(!name.contains(' '), "`{name}` is no name");
            names.push(quoted(name));
        }
    }
    let about = "The cipher suites of TLS 1.2 that HTTP/2 prohibits (RFC 9113, A).";
    let lean = format!("\n{}def prohibitedSuites : List String := {}\n", comment(about, 0), listed(&names));
    Ok(Definition { module: HTTP2, lean })
}

/// The cipher suites of TLS 1.2 with their parts, and the sizes of these.
fn older_suites(text: &mut Reading) -> Result<Vec<Definition>> {
    let head = text.example("§C", "Cipher Suite ")?;
    ensure!(
        head.text().split_whitespace().eq(["Cipher", "Suite", "Key", "Cipher", "Mac", "Exchange"]),
        "§C has other columns: {}",
        head.text()
    );
    let own = places(text, "C", |one| one.lines[0].starts_with("TLS_NULL_WITH_NULL_NULL "))?;
    ensure!(own.len() == 1, "§C has {} lists of cipher suites", own.len());
    let mut suites = Vec::new();
    for line in text.example_at("§C", own[0])?.lines {
        let cells: Vec<&str> = line.split_whitespace().collect();
        ensure!(
            cells.len() == 4 && cells[0].starts_with("TLS_"),
            "`{line}` is no cipher suite with its parts"
        );
        suites.push(format!("({})", cells.into_iter().map(quoted).collect::<Vec<_>>().join(", ")));
    }
    let number = |cell: &String| -> Result<String> {
        cell.parse::<u64>().map(|own| own.to_string()).with_context(|| format!("`{cell}` is no number"))
    };
    let ciphers = text.columns("§C", &["Cipher", "Type", "Key Material", "IV Size", "Block Size"])?;
    let ciphers = ciphers.rows.iter().map(|row| {
        let is_block = match row[1].as_str() {
            "Block" => true,
            "Stream" => false,
            other => bail!("`{other}` is no type of a cipher"),
        };
        let block = if row[4] == "N/A" { "none".to_string() } else { format!("some {}", number(&row[4])?) };
        Ok(format!("({}, {is_block}, {}, {}, {block})", quoted(&row[0]), number(&row[2])?, number(&row[3])?))
    });
    let ciphers: Vec<String> = ciphers.collect::<Result<_>>()?;
    let macs = text.columns("§C", &["MAC", "Algorithm", "mac_length", "mac_key_length"])?;
    let macs = macs.rows.iter().map(|row| {
        Ok(format!("({}, {}, {}, {})", quoted(&row[0]), quoted(&row[1]), number(&row[2])?, number(&row[3])?))
    });
    let macs: Vec<String> = macs.collect::<Result<_>>()?;
    let definition = |about: &str, name: &str, of: &str, rows: &[String]| Definition {
        module: TLS12,
        lean: format!(
            "\n{}def {name} : List ({of}) := {}\n",
            comment(&format!("{about} (RFC 5246, C)."), 0),
            listed(rows)
        ),
    };
    Ok(vec![
        definition(
            "The cipher suites: each with its key exchange, its cipher and its MAC",
            "suites",
            "String × String × String × String",
            &suites,
        ),
        definition(
            "The ciphers: whether one works on blocks, how many bytes its key and its initialization vector have, and how many a block",
            "ciphersOfSuites",
            "String × Bool × Nat × Nat × Option Nat",
            &ciphers,
        ),
        definition(
            "The MACs: the algorithm, how many bytes one has, and how many its key",
            "macsOfSuites",
            "String × String × Nat × Nat",
            &macs,
        ),
    ])
}

/// The groups of RFC 7919, each with its name, its number in the registry, its generator and its prime.
fn finite_fields(text: &mut Reading) -> Result<Definition> {
    let mut rows = Vec::new();
    for i in 1..=5 {
        let section = format!("A.{i}");
        let own = text.sections().iter().find(|one| one.name == section);
        let name = own.with_context(|| format!("no §{section}"))?.title.clone();
        let place = format!("§{section}");
        let [number] = text.numbers(&place, "has registry value {n} and is calculated from the")?;
        // Its own words stand at the end of a page, and so with the paragraph before it. Its half, q, begins with 7.
        let own = places(text, &section, |one| one.lines[0].trim_start().starts_with("FFFFFFFF"))?;
        ensure!(own.len() == 1, "§{section} has {} primes", own.len());
        let digits: String = text.example_at(&place, own[0])?.lines.concat().split_whitespace().collect();
        let digits = digits.to_lowercase();
        ensure!(digits.bytes().all(|b| b.is_ascii_hexdigit()), "`{digits}` is no number");
        let [generator] = text.numbers(&place, "The generator is: g = {n}")?;
        rows.push(format!("({}, {number}, {generator}, 0x{digits})", quoted(&name)));
    }
    let about =
        "The groups over finite fields: name, number in the registry, generator and prime (RFC 7919, A).";
    let lean = format!(
        "\n{}def finiteFields : List (String × Nat × Nat × Nat) := {}\n",
        comment(about, 0),
        listed(&rows)
    );
    Ok(Definition { module: TLS, lean })
}

/// HPACK's code: `( 47)  |011000  18  [ 6]`, for each octet and for the end of a string.
fn huffman(text: &mut Reading) -> Result<Definition> {
    let is_row = |line: &str| line.contains('|') && line.trim_end().ends_with(']');
    let head = ["code", "code as bits as hex len", "sym aligned to MSB aligned in", "to LSB bits"];
    let (mut rows, mut heads) = (Vec::new(), Vec::new());
    for i in places(text, "B", |one| one.lines.iter().any(|line| is_row(line)))? {
        for line in text.example_at("§B", i)?.lines {
            if !is_row(&line) {
                heads.push(line.split_whitespace().collect::<Vec<_>>().join(" "));
                continue;
            }
            ensure!(
                heads.iter().filter(|line| !line.is_empty()).eq(head.iter()),
                "the table has another head"
            );
            let (symbol, rest) = line.split_once("  |").context("a symbol and its code")?;
            // The sign itself can be a parenthesis: `'(' ( 40)`.
            let (before, number) = symbol
                .trim_end()
                .strip_suffix(')')
                .and_then(|own| own.rsplit_once('('))
                .context("a symbol")?;
            let (before, number): (&str, usize) = (before.trim(), number.trim().parse()?);
            let words: Vec<&str> = rest.split_whitespace().collect();
            let (bits, words) = words.split_first().context("the bits of a code")?;
            let length = words[1..].concat();
            let length: usize = length.trim_matches(['[', ']']).parse()?;
            let bits = bits.replace('|', "");
            let code = u64::from_str_radix(words[0], 16)?;
            ensure!(
                bits.len() == length && u64::from_str_radix(&bits, 2)? == code,
                "`{line}` contradicts itself"
            );
            ensure!(number == rows.len(), "the code of {number} stands behind that of {}", rows.len());
            let is_right = match number {
                256 => before == "EOS",
                32..127 => before == format!("'{}'", char::from(number as u8)),
                _ => before.is_empty(),
            };
            ensure!(is_right, "`{line}` has another character than its number");
            rows.push(format!("(0x{code:x}, {length})"));
        }
    }
    ensure!(rows.len() == 257, "{} codes", rows.len());
    let lines: Vec<String> = rows.chunks(8).map(|row| row.join(", ")).collect();
    let about = "The code of each octet, and behind them that of the end of a string, EOS: its bits as a number, and how many there are (RFC \
                 7541, B).";
    let lean = format!("\n{}def huffmanCode : Array (Nat × Nat) := #{}\n", comment(about, 0), listed(&lines));
    Ok(Definition { module: HPACK, lean })
}

/// A static table, with the first index that it has.
fn static_table(
    text: &mut Reading,
    head: &[&str],
    first: usize,
    (module, about): (&'static str, &str),
) -> Result<Definition> {
    let table = self::rows(text, "A", head)?;
    let mut rows = Vec::new();
    for (i, row) in table.iter().enumerate() {
        ensure!(row[0] == (i + first).to_string(), "the entry {} stands at {}", row[0], i + first);
        rows.push(format!("({}, {})", quoted(&row[1]), quoted(&row[2])));
    }
    let lean =
        format!("\n{}def staticTable : List (String × String) := {}\n", comment(about, 0), listed(&rows));
    Ok(Definition { module, lean })
}

/// `:method: GET`, also when it begins with a colon.
fn field(line: &str) -> Result<(String, String)> {
    let end = line
        .char_indices()
        .skip(1)
        .find(|(_, c)| *c == ':')
        .with_context(|| format!("`{line}` is no field"))?
        .0;
    Ok((line[..end].to_string(), line[end + 1..].trim().to_string()))
}

/// What a line of a header block's section belongs to.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Part {
    Encoded,
    Dump,
    Process,
    Table,
    Decoded,
}

/// The header blocks of HPACK's examples.
fn blocks(text: &mut Reading) -> Result<Vec<Block>> {
    let sections = text.sections().iter().map(|one| one.name.clone());
    let is_one =
        |name: &String| name.starts_with("C.") && name.matches('.').count() == 2 && !name.starts_with("C.1.");
    let mut found = Vec::new();
    for section in sections.filter(is_one).collect::<Vec<_>>() {
        let passage = text.passage(&format!("§{section}"), "Header list to encode:", None)?;
        let mut own = Block {
            section,
            fields: vec![],
            bytes: String::new(),
            table: vec![],
            size: None,
            is_empty: false,
            process: vec![],
        };
        let (mut parts, mut decoded, mut process) = (Vec::new(), Vec::new(), String::new());
        for line in passage.lines().filter(|line| !line.trim().is_empty()) {
            let trimmed = line.trim();
            let part = match trimmed {
                "Header list to encode:" => Part::Encoded,
                "Hex dump of encoded data:" => Part::Dump,
                "Decoding process:" => Part::Process,
                "Dynamic Table (after decoding):" => Part::Table,
                "Dynamic table (after decoding): empty." => {
                    own.is_empty = true;
                    Part::Table
                }
                "Decoded header list:" => Part::Decoded,
                _ => {
                    let part = *parts
                        .last()
                        .with_context(|| format!("§{} begins with something else", own.section))?;
                    own.take(part, line, &mut decoded, &mut process)
                        .with_context(|| format!("§{}: `{line}`", own.section))?;
                    continue;
                }
            };
            parts.push(part);
        }
        let all = [Part::Encoded, Part::Dump, Part::Process, Part::Table, Part::Decoded];
        ensure!(parts == all, "§{} does not have each part once and in its order", own.section);
        ensure!(
            own.is_empty == own.table.is_empty(),
            "§{} says something else of its table than it shows",
            own.section
        );
        ensure!(decoded == own.fields, "§{} decodes something else than it encodes", own.section);
        ensure!(process == own.bytes, "§{} explains other bytes", own.section);
        let sum: u64 = own.table.iter().map(|(size, ..)| size).sum();
        ensure!(
            sum == own.size.unwrap_or(0),
            "§{}: the entries of the table have {sum} bytes, and not {:?}",
            own.section,
            own.size
        );
        found.push(own);
    }
    Ok(found)
}

impl Block {
    fn take(
        &mut self,
        part: Part,
        whole: &str,
        decoded: &mut Vec<(String, String)>,
        process: &mut String,
    ) -> Result<()> {
        let line = whole.trim();
        let digits = |own: &str| own.split_whitespace().collect::<String>();
        match part {
            Part::Encoded => self.fields.push(field(line)?),
            Part::Decoded => decoded.push(field(line)?),
            Part::Dump => {
                let (bytes, shown) = line.split_once('|').context("bytes and what they are")?;
                let own = digits(bytes);
                let characters: String = (0..own.len() / 2)
                    .map(|i| u8::from_str_radix(&own[2 * i..2 * i + 2], 16).map(char::from))
                    .map(|c| c.map(|c| if (' '..='~').contains(&c) { c } else { '.' }))
                    .collect::<Result<_, _>>()?;
                ensure!(characters.trim() == shown.trim(), "the bytes are `{characters}`");
                self.bytes += &own;
            }
            Part::Process => {
                *process += &digits(line.split_once('|').context("bytes and what they are")?.0);
                self.process.push(whole.strip_prefix("   ").unwrap_or(whole).trim_end().to_string());
            }
            Part::Table => {
                if let Some(size) = line.strip_prefix("Table size:") {
                    ensure!(self.size.replace(size.trim().parse()?).is_none(), "its size stands twice");
                } else if line.starts_with('[') {
                    ensure!(self.size.is_none(), "an entry behind the size of the table");
                    let (head, entry) = line.split_once(") ").context("an entry and its size")?;
                    let (number, size) =
                        head.split_once("] (s =").context("the number of an entry and its size")?;
                    ensure!(
                        number.trim_start_matches('[').trim() == (self.table.len() + 1).to_string(),
                        "its number"
                    );
                    let (name, value) = field(entry)?;
                    self.table.push((size.trim().parse()?, name, value));
                } else {
                    let (.., value) = self.table.last_mut().context("an entry that goes on")?;
                    *value += &format!(" {line}");
                }
            }
        }
        Ok(())
    }

    fn lean(&self) -> String {
        let pairs = |all: &[(String, String)]| {
            let all: Vec<String> =
                all.iter().map(|(name, value)| format!("({}, {})", quoted(name), quoted(value))).collect();
            format!("[{}]", all.join(", "))
        };
        let table: Vec<String> = self
            .table
            .iter()
            .map(|(size, name, value)| format!("({size}, {}, {})", quoted(name), quoted(value)))
            .collect();
        format!(
            "\n/-- (RFC 7541, {})\n```\n{}\n```\n-/\ndef c{} : Block where\n  fields := {}\n  bytes := \"{}\"\n  table := [{}]\n  size := {}\n",
            self.section,
            self.process.join("\n"),
            self.section.trim_start_matches("C.").replace('.', "_"),
            pairs(&self.fields),
            self.bytes,
            table.join(", "),
            self.size.unwrap_or(0)
        )
    }
}

/// What stands over the columns of the first one.
const HEADS: [&str; 2] = ["Data | Interpretation", "| Encoder's Dynamic Table"];

/// The pieces of the exchange between two ends of QPACK (RFC 9204, B), each with the table behind it.
fn exchanges(text: &mut Reading) -> Result<Vec<Piece>> {
    let sections = text.sections().iter().map(|one| one.name.clone()).filter(|name| name.starts_with("B."));
    let (mut found, mut heads): (Vec<Piece>, usize) = (Vec::new(), 0);
    for section in sections.collect::<Vec<_>>() {
        // The first section has the heads of the columns in front.
        let first = if section == "B.1" { "Data " } else { "Stream: " };
        let passage = text.passage(&format!("§{section}"), first, None)?;
        let at = |line: &str| format!("§{section}: `{line}`");
        let mut is_table = false;
        for line in passage.lines().filter(|line| !line.trim().is_empty()) {
            let trimmed = line.trim();
            if let Some(expected) = HEADS.get(heads).filter(|_| section == "B.1" && found.is_empty()) {
                ensure!(trimmed.split_whitespace().collect::<Vec<_>>().join(" ") == *expected, at(line));
                heads += 1;
                continue;
            }
            if let Some(stream) = trimmed.strip_prefix("Stream: ") {
                ensure!(
                    found.last().is_none_or(|own| own.size != u64::MAX),
                    at("the table of the one before")
                );
                found.push(Piece {
                    section: section.clone(),
                    stream: stream.to_string(),
                    bytes: String::new(),
                    table: vec![],
                    known: usize::MAX,
                    size: u64::MAX,
                    shown: vec![],
                });
                is_table = false;
            }
            let own = found.last_mut().with_context(|| at(line))?;
            own.shown.push(line.strip_prefix("   ").unwrap_or(line).trim_end().to_string());
            if trimmed.starts_with("Stream: ") {
            } else if trimmed.split_whitespace().eq(["Abs", "Ref", "Name", "Value"]) {
                is_table = true;
            } else if !is_table {
                let (bytes, _) = line.split_once('|').with_context(|| at(line))?;
                let bytes: String = bytes.split_whitespace().collect();
                ensure!(bytes.chars().all(|c| c.is_ascii_hexdigit()), at(line));
                own.bytes += &bytes;
            } else if trimmed == "^-- acknowledged --^" {
                ensure!(own.known == usize::MAX, at(line));
                own.known = own.table.len();
            } else if let Some(size) = trimmed.strip_prefix("Size=") {
                own.size = size.parse().with_context(|| at(line))?;
                let sum: usize =
                    own.table.iter().map(|(.., name, value)| name.len() + value.len() + 32).sum();
                ensure!(sum as u64 == own.size && own.known != usize::MAX, "{}, but {sum}", at(line));
            } else {
                let words: Vec<&str> = trimmed.split_whitespace().collect();
                let [absolute, references, name, value] = words[..] else { bail!(at(line)) };
                own.table.push((absolute.parse()?, references.parse()?, name.to_string(), value.to_string()));
            }
        }
        ensure!(found.last().is_some_and(|own| own.size != u64::MAX), "§{section} ends within a table");
    }
    Ok(found)
}

impl Piece {
    fn lean(&self, number: usize) -> String {
        let table: Vec<String> = self
            .table
            .iter()
            .map(|(at, by, name, value)| format!("({at}, {by}, {}, {})", quoted(name), quoted(value)))
            .collect();
        let name = self.section.trim_start_matches("B.");
        format!(
            "\n/-- (RFC 9204, {})\n```\n{}\n```\n-/\ndef b{name}_{number} : Piece where\n  stream := {}\n  bytes := \"{}\"\n  table := [{}]\n  known := {}\n  size := {}\n",
            self.section,
            self.shown.join("\n"),
            quoted(&self.stream),
            self.bytes,
            table.join(", "),
            self.known,
            self.size
        )
    }
}

/// Whether a line begins a request or a response.
fn is_start(line: &str) -> bool {
    let has_status = |rest: &str| rest.len() > 4 && rest.as_bytes()[..3].iter().all(u8::is_ascii_digit);
    line.strip_prefix("HTTP/1.1 ").is_some_and(has_status)
        || line.ends_with(" HTTP/1.1") && line.split(' ').count() == 3
}

/// The fields and messages that a text shows.
fn shown(text: &mut Reading, said: &mut Said) -> Result<()> {
    let mut places = Vec::new();
    for section in text.sections() {
        for (i, paragraph) in section.paragraphs.iter().enumerate() {
            let first = paragraph.lines[0].trim();
            let name = first.split_once(':').map(|(name, _)| name);
            let is_field =
                name.is_some_and(|name| SHOWN_FIELDS.contains(&name)) && !paragraph.lines[0].contains(":  ");
            let is_body = first.starts_with("--THIS_STRING") || first.starts_with("...the ");
            if is_start(first) || is_field || is_body {
                places.push((section.name.clone(), i, is_body, is_start(first)));
            }
        }
    }
    for (section, i, is_body, is_message) in places {
        let lines = text.example_at(&format!("§{section}"), i)?.lines;
        let left = lines[0].len() - lines[0].trim_start().len();
        // A line further to the right goes on with the one before it.
        let mut own: Vec<String> = Vec::new();
        for line in &lines {
            match own.last_mut() {
                Some(last) if line.len() - line.trim_start().len() > left => {
                    *last += &format!(" {}", line.trim())
                }
                _ => own.push(line.trim().to_string()),
            }
        }
        let whole: String = own.iter().map(|line| line.clone() + "\r\n").collect();
        if is_body {
            let (_, last) = said.messages.last_mut().context("a body behind a message")?;
            // An empty line is between the fields of a part and what it has.
            last.push_str("\r\n");
            last.push_str(&whole);
        } else if is_message {
            said.messages.push((section, whole));
        } else {
            for line in own {
                let (name, value) = field(&line)?;
                said.fields.push((section.clone(), name, value));
            }
        }
    }
    Ok(())
}

pub fn read(name: &'static str, text: &mut Reading) -> Result<Said> {
    let mut said = Said {
        text: name,
        definitions: vec![],
        fields: vec![],
        messages: vec![],
        blocks: vec![],
        exchanges: vec![],
    };
    if SHOWS.contains(&name) {
        shown(text, &mut said)?;
    }
    for (_, section, module, of, about) in CODES.iter().filter(|(text, ..)| *text == name) {
        said.definitions
            .extend(codes(text, name, section, (module, of), about).with_context(|| format!("§{section}"))?);
    }
    for table in TABLES.iter().filter(|table| table.text == name) {
        said.definitions.push(table.read(text)?);
    }
    match name {
        "rfc7541" => {
            let about = "The static table: the fields that both sides know, from index 1 on (RFC 7541, A).";
            let head = ["Index", "Header Name", "Header Value"];
            said.definitions.push(static_table(text, &head, 1, (HPACK, about))?);
            said.definitions.push(huffman(text)?);
            said.blocks = blocks(text)?;
        }
        "rfc9113" => said.definitions.push(suites(text)?),
        "rfc9000" => said.definitions.extend(parameters(text)?),
        "rfc9204" => {
            let about = "The static table: the fields that both sides know, from index 0 on (RFC 9204, A).";
            said.definitions.push(static_table(text, &["Index", "Name", "Value"], 0, (QPACK, about))?);
            said.exchanges = exchanges(text)?;
        }
        "rfc7919" => said.definitions.push(finite_fields(text)?),
        "rfc5246" => said.definitions.extend(older_suites(text)?),
        _ => {}
    }
    Ok(said)
}

/// What is generated from all of these texts.
pub fn files<T: std::borrow::Borrow<Said>>(all: &[T]) -> Files {
    let mut files = Files::new();
    for (path, space, about) in MODULES {
        let definitions =
            all.iter().flat_map(|said| &said.borrow().definitions).filter(|own| own.module == path);
        let body: String = definitions.map(|own| own.lean.as_str()).collect();
        files.push(module(path, &[], about, space, &[], &body));
    }
    for said in all.iter().map(std::borrow::Borrow::borrow) {
        let number = said.text.trim_start_matches("rfc");
        let mut body = String::new();
        let sections = |all: Vec<&String>| {
            let mut all: Vec<String> = all.into_iter().map(|section| place(said.text, section)).collect();
            all.dedup();
            all.join("; ")
        };
        if !said.fields.is_empty() {
            let places = sections(said.fields.iter().map(|(section, ..)| section).collect());
            let rows =
                said.fields.iter().map(|(_, name, value)| format!("({}, {})", quoted(name), quoted(value)));
            let about = comment(&format!("The fields that it shows ({places})."), 0);
            body += &format!(
                "\n{about}def fields : List (String × String) := {}\n",
                listed(&rows.collect::<Vec<_>>())
            );
        }
        if !said.messages.is_empty() {
            let places = sections(said.messages.iter().map(|(section, _)| section).collect());
            let rows: Vec<String> = said.messages.iter().map(|(_, own)| quoted(own)).collect();
            let about =
                comment(&format!("The messages that it shows, without the content of most ({places})."), 0);
            body += &format!("\n{about}def messages : List String := {}\n", listed(&rows));
        }
        if !said.blocks.is_empty() {
            body += "\n/-- A header block: the fields, the bytes that they are, and the dynamic table behind it with the size of each entry and of all. -/\n\
                     structure Block where\n  fields : List (String × String)\n  bytes : String\n  table : List (Nat × String × String)\n  size : Nat\nderiving Repr\n";
            body.extend(said.blocks.iter().map(Block::lean));
        }
        if !said.exchanges.is_empty() {
            body += "\n/-- A piece of the exchange: its stream, its bytes, and the encoder's dynamic table behind it: each entry with its absolute index, how many sections wait for it, its name and its value, how many of them the decoder has acknowledged, and the size of all. -/\n\
                     structure Piece where\n  stream : String\n  bytes : String\n  table : List (Nat × Nat × String × String)\n  known : Nat\n  size : Nat\nderiving Repr\n";
            let mut number = 0;
            let mut section = "";
            for own in &said.exchanges {
                number = if own.section == section { number + 1 } else { 1 };
                section = &own.section;
                body += &own.lean(number);
            }
        }
        if !body.is_empty() {
            let about = match said.exchanges.len() {
                0 => format!("What RFC {number} shows as examples: fields, messages and header blocks."),
                _ => format!("What RFC {number} shows as an example: what goes from one end to the other."),
            };
            files.push(module(
                &format!("Examples/Shown{number}"),
                &[],
                &about,
                &format!("Net.Examples.Shown{number}"),
                &[],
                &body,
            ));
        }
    }
    files
}

pub fn count(all: &[Said]) -> String {
    let of = |f: fn(&Said) -> usize| all.iter().map(f).sum::<usize>();
    format!(
        "{} lists, codes and tables, {} fields, {} messages and {} header blocks of {} texts",
        of(|said| said.definitions.len()),
        of(|said| said.fields.len()),
        of(|said| said.messages.len()),
        of(|said| said.blocks.len()),
        all.len()
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lines(text: &str) -> Vec<String> {
        text.lines().map(str::to_string).collect()
    }

    /// spec 069 FR9: a code of QUIC is there with all that its list says of it, its name too, and one can stand for a range of numbers.
    #[test]
    fn codes_can_be_ranges() {
        let text = "\n1.  Codes\n\n   NO_ERROR (0x00):  All is\n      well.\n\n   CRYPTO_ERROR (0x0100-0x01ff):  Not so.  No.\n";
        let found = codes(&mut Reading::new(text), "rfc9000", "1", (QUIC, "ErrorCode"), "A code.").unwrap();
        let lean: String = found.iter().map(|own| own.lean.as_str()).collect();
        let expected = "
/-- A code. \"NO_ERROR (0x00): All is well.\" (RFC 9000, 1) -/
def ErrorCode.NO_ERROR : Nat := 0x00

/-- A code. \"CRYPTO_ERROR (0x0100-0x01ff): Not so. No.\" (RFC 9000, 1) -/
def ErrorCode.CRYPTO_ERROR : Nat × Nat := (0x100, 0x1ff)
";
        assert_eq!(lean, expected);
    }

    /// spec 069 FR2, FR8: a code is one in a list, `NAME (0x01):`, or an entry of a registry, whose lines stand there once and in their order.
    #[test]
    fn codes_are_read_from_lists_and_registries() {
        let text = "\n1.  Codes\n\n   Words (0x5) are none.\n\n   NO_ERROR (0x00):  All is\n      well.\n\n   A_B1 (0x1f):  Not so.\n";
        let as_errors = (HTTP2, "ErrorCode");
        let found = codes(&mut Reading::new(text), "rfc9113", "1", as_errors, "A code.").unwrap();
        let of: Vec<&str> = found.iter().map(|own| own.lean.trim().lines().last().unwrap()).collect();
        assert_eq!(of, ["def ErrorCode.NO_ERROR : Nat := 0x00", "def ErrorCode.A_B1 : Nat := 0x1f"]);
        assert!(found[0].lean.contains("\"All is well.\" (see RFC 9113, 1)"));
        assert!(
            codes(&mut Reading::new("\n1.  Codes\n\n   None.\n"), "rfc9113", "1", as_errors, "").is_err()
        );
        let entry = "   Code:  0x8\n   Name:  SETTINGS_X\n   Initial Value:  0\n   Reference:  This document";
        let own = registered(&lines(entry)).unwrap();
        assert_eq!((own.code, &own.name[..], own.others.len()), (8, "SETTINGS_X", 2));
        let wrong = [
            entry.replace("Code:  0x8\n", ""),
            entry.replace("   Initial Value:  0\n", "   Initial Value:  0\n   Initial Value:  0\n"),
            entry.replace("This document", "RFC 1"),
            entry.replace("Initial Value", "Initial"),
            format!("{entry}\n   Initial Value:  0"),
        ];
        assert!(wrong.iter().all(|own| registered(&lines(own)).is_err()));
    }

    /// spec 069 FR2, FR8: a table has the head that is expected, and as many columns in each row.
    #[test]
    fn tables_of_registries_are_read_with_their_heads() {
        let text = "\n1.  T\n\n   +======+=====+\n   | Name | Ref |\n   +======+=====+\n   | a    | 4.1 |\n   +------+-----+\n   | b    | 4.2 |\n   +------+-----+\n";
        let read = |head: &[&str]| rows(&mut Reading::new(text), "1", head);
        assert_eq!(read(&["Name", "Ref"]).unwrap(), [["a", "4.1"], ["b", "4.2"]]);
        assert!(read(&["Name", "Section"]).is_err() && read(&["Name"]).is_err());
    }

    /// spec 069 FR9: a piece of QPACK's example has its bytes, and the table behind it with the size of its entries.
    #[test]
    fn exchanges_have_the_size_of_their_tables() {
        let text = "\n1.  Before\n\n   Words.\n\nAppendix A.  A\n\nAppendix B.  B\n\nB.1.  C\n\n   Words of it.\n\n   Data                | Interpretation\n                                | Encoder's Dynamic Table\n\n   Stream: Encoder\n   4101 6101 62        | Insert\n                       |  (a=b)\n\n                                 Abs Ref Name        Value\n                                 ^-- acknowledged --^\n                                  0   1  a           b\n                                 Size=34\n";
        let read = |text: &str| exchanges(&mut Reading::new(text));
        let own = read(text).unwrap();
        assert_eq!(
            (own.len(), &own[0].stream[..], &own[0].bytes[..], own[0].known),
            (1, "Encoder", "4101610162", 0)
        );
        assert_eq!(own[0].table, [(0, 1, "a".to_string(), "b".to_string())]);
        for (from, to) in [
            ("Size=34", "Size=35"),
            ("                                 Size=34\n", ""),
            ("                                 ^-- acknowledged --^\n", ""),
            ("4101 6101 62 ", "4101 61xx 62 "),
            ("a           b", "a"),
        ] {
            assert!(read(&text.replacen(from, to, 1)).is_err(), "{to}");
        }
    }

    /// spec 069 FR2, FR8: a header block of HPACK's examples has all of its parts, and these say the same: the fields, the bytes with their signs, how
    /// they are read, and the table with its size.
    #[test]
    fn header_blocks_say_the_same_in_each_part() {
        let text = "\n1.  Before\n\n   Words.\n\nAppendix A.  A\n\nAppendix B.  B\n\nAppendix C.  Examples\n\nC.1.  D\n\nC.2.  E\n\nC.2.1.  F\n\n   Header list to encode:\n\n   a: b\n\n   Hex dump of encoded data:\n\n   4001 6101 62                            | @.a.b\n\n   \
                    Decoding process:\n\n   40                                      | == Literal indexed ==\n   01 61 01 62                             | a: b\n\n   \
                    Dynamic Table (after decoding):\n\n   [  1] (s =  34) a: b\n         Table size:  34\n\n   Decoded header list:\n\n   a: b\n";
        let read = |text: &str| blocks(&mut Reading::new(text));
        let own = read(text).unwrap();
        assert_eq!((own.len(), &own[0].bytes[..], own[0].size), (1, "4001610162", Some(34)));
        assert_eq!(own[0].table, [(34, "a".to_string(), "b".to_string())]);
        for (from, to) in [
            ("4001 6101 62 ", "4001 6101 63 "),
            ("01 61 01 62 ", "01 61 01 63 "),
            ("Table size:  34", "Table size:  35"),
            ("   Decoded header list:\n\n   a: b", "   Decoded header list:\n\n   a: c"),
            ("   Decoding process:\n", "   Decoding process:\n\n   Decoding process:\n"),
            ("[  1]", "[  2]"),
        ] {
            assert!(read(&text.replacen(from, to, 1)).is_err(), "{to}");
        }
    }
}
