//! Bytes that the texts print as examples, with which the tests hold what is generated to them.

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::pages::Paragraph;
use rfc_text::reading::Reading;

use crate::lean::comment;

/// What a text prints: where, by which name we call it, how the text computes it, if it says so, and what it is.
pub struct Example {
    section: &'static str,
    name: &'static str,
    how: String,
    value: Value,
}

/// How the lines of an example are read. Two spaces and `;` begin a comment.
#[derive(Clone, Copy)]
enum Form {
    /// Those that begin with this are each one text, without it.
    Lines(&'static str),
    /// `"foo ,bar,"`: each between its quotes.
    Quoted,
    /// All of them are one text that begins with this, broken for the page only.
    Folded(&'static str),
    /// All of them are one text whose lines have an end.
    Whole,
    /// The same with an empty line behind them.
    Message,
    /// Rows of a table that begin with this: the cells of each, with a `|` between two.
    Rows(&'static str),
}

/// A paragraph with texts that a grammar gives, or does not give, by its section and a line of it, with our name for them. Those with the same name
/// are one list.
struct Shown {
    text: &'static str,
    section: &'static str,
    line: &'static str,
    form: Form,
    name: &'static str,
}

const fn shown(
    text: &'static str,
    section: &'static str,
    line: &'static str,
    form: Form,
    name: &'static str,
) -> Shown {
    Shown { text, section, line, form, name }
}

const ALL: Form = Form::Lines("");
const ALT_SVC: Form = Form::Lines("Alt-Svc: ");
const ATTRIBUTE: Form = Form::Lines("a=");
const CACHE_CONTROL: Form = Form::Lines("Cache-Control: ");
const LIST: Form = Form::Lines("Example-List: ");
const DICTIONARY: Form = Form::Lines("Example-Dict: ");
const INTEGER: Form = Form::Lines("Example-Integer: ");
const SIMULCAST: Form = Form::Lines("a=simulcast:");
const LINK: Form = Form::Folded("Link: ");

const SHOWN: [Shown; 85] = [
    shown("rfc3986", "1.1.2", "ftp://", ALL, "uris"),
    shown("rfc3986", "1.1.2", "http://", ALL, "uris"),
    shown("rfc3986", "1.1.2", "ldap://", ALL, "uris"),
    shown("rfc3986", "1.1.2", "mailto:", ALL, "uris"),
    shown("rfc3986", "1.1.2", "news:", ALL, "uris"),
    shown("rfc3986", "1.1.2", "tel:", ALL, "uris"),
    shown("rfc3986", "1.1.2", "telnet://", ALL, "uris"),
    shown("rfc3986", "1.1.2", "urn:", ALL, "uris"),
    shown("rfc9110", "5.6.1.2", "\"foo,bar\"", Form::Quoted, "lists"),
    shown("rfc9110", "5.6.1.2", "\"\"", Form::Quoted, "no_lists"),
    shown("rfc9110", "5.6.7", "Sun, 06 Nov 1994", ALL, "dates"),
    shown("rfc9110", "5.6.7", "Sunday, 06-Nov-94", ALL, "dates"),
    shown("rfc9110", "8.3.1", "text/html;charset=utf-8", ALL, "media_types"),
    shown("rfc9110", "14.1.2", "bytes=500-999", ALL, "ranges"),
    shown("rfc9110", "14.1.2", "bytes=-500", ALL, "ranges"),
    shown("rfc9110", "14.1.2", "bytes=9500-", ALL, "ranges"),
    shown("rfc9110", "14.1.2", "bytes=0-0,-1", ALL, "ranges"),
    shown("rfc9110", "14.1.2", "bytes= 0-999", ALL, "ranges"),
    shown("rfc9110", "14.1.2", "bytes=500-600", ALL, "ranges"),
    shown("rfc9111", "5.2.3", "Cache-Control: private", CACHE_CONTROL, "directives"),
    shown("rfc5861", "3.1", "Cache-Control: max-age=600", CACHE_CONTROL, "directives"),
    shown("rfc5861", "4.1", "Cache-Control: max-age=600", CACHE_CONTROL, "directives"),
    shown("rfc5861", "4.1", "Cache-Control: max-age=600", CACHE_CONTROL, "directives"),
    shown("rfc9112", "3.2.1", "GET /where", Form::Message, "requests"),
    shown("rfc9112", "3.2.2", "GET http://", Form::Message, "requests"),
    shown("rfc9112", "3.2.3", "CONNECT www", Form::Message, "requests"),
    shown("rfc9112", "3.2.4", "OPTIONS http://", Form::Message, "requests"),
    shown("rfc9112", "3.2.4", "OPTIONS * HTTP/1.1", Form::Message, "requests"),
    shown("rfc7838", "3", "Alt-Svc: h2=\":8000\"", ALT_SVC, "alternatives"),
    shown("rfc7838", "3", "Alt-Svc: h2=\"new", ALT_SVC, "alternatives"),
    shown("rfc7838", "3", "Alt-Svc: h2=\"alt", ALT_SVC, "alternatives"),
    shown("rfc7838", "3.1", "Alt-Svc: h2=\":443\"; ma=3600", ALT_SVC, "alternatives"),
    shown("rfc7838", "3.1", "Alt-Svc: h2=\":443\"; ma=2592000", ALT_SVC, "alternatives"),
    shown("rfc7838", "3", "| ALPN protocol name", Form::Rows("| "), "names"),
    shown("rfc7838", "3.1", "HTTP/1.1 200 OK", Form::Message, "responses"),
    shown("rfc7838", "5", "GET /thing", Form::Message, "requests"),
    shown("rfc6750", "2.1", "Authorization: Bearer", Form::Lines("Authorization: "), "credentials"),
    shown("rfc6266", "5", "Content-Disposition: Attachment", Form::Folded(""), "dispositions"),
    shown("rfc6266", "5", "Content-Disposition: INLINE", Form::Folded(""), "dispositions"),
    shown("rfc6266", "5", "Content-Disposition: attachment", Form::Folded(""), "dispositions"),
    shown("rfc6266", "5", "Content-Disposition: attachment", Form::Folded(""), "dispositions"),
    shown("rfc8288", "3.5", "Link: <http://example.com/TheBook", LINK, "links"),
    shown("rfc8288", "3.5", "Link: </>", LINK, "links"),
    shown("rfc8288", "3.5", "Link: </terms>", LINK, "links"),
    shown("rfc8288", "3.5", "Link: </TheBook/chapter2>", LINK, "links"),
    shown("rfc8288", "3.5", "Link: <http://example.org/>", LINK, "links"),
    shown("rfc8288", "3.5", "Link: <https://example.org/>; rel=\"start\",", LINK, "links"),
    shown(
        "rfc6455",
        "9.1",
        "Sec-WebSocket-Extensions: foo, bar",
        Form::Lines("Sec-WebSocket-Extensions: "),
        "extensions",
    ),
    shown("rfc9651", "3.1", "Example-List: sugar, tea, rum", LIST, "lists"),
    shown("rfc9651", "3.1", "Example-List: sugar, tea, rum", LIST, "lists"),
    shown("rfc9651", "3.1.1", "Example-List: (\"foo\" \"bar\")", LIST, "lists"),
    shown("rfc9651", "3.1.1", "Example-List: (\"foo\"; a=1", LIST, "lists"),
    shown("rfc9651", "3.1.2", "Example-List: abc;a=1", LIST, "lists"),
    shown("rfc9651", "3.2", "Example-Dict: en=", DICTIONARY, "dictionaries"),
    shown("rfc9651", "3.2", "Example-Dict: a=?0", DICTIONARY, "dictionaries"),
    shown("rfc9651", "3.2", "Example-Dict: rating=", DICTIONARY, "dictionaries"),
    shown("rfc9651", "3.2", "Example-Dict: a=(1 2)", DICTIONARY, "dictionaries"),
    shown("rfc9651", "3.1.2", "Example-Integer: 1; a", INTEGER, "items"),
    shown("rfc9651", "3.3", "Example-Integer: 5", INTEGER, "items"),
    shown("rfc9651", "3.3", "Example-Integer: 5; foo", INTEGER, "items"),
    shown("rfc9651", "3.3.1", "Example-Integer: 42", INTEGER, "items"),
    shown("rfc9651", "3.3.2", "Example-Decimal: 4.5", Form::Lines("Example-Decimal: "), "items"),
    shown("rfc9651", "3.3.3", "Example-String: ", Form::Lines("Example-String: "), "items"),
    shown("rfc9651", "3.3.4", "Example-Token: ", Form::Lines("Example-Token: "), "items"),
    shown("rfc9651", "3.3.5", "Example-ByteSequence: ", Form::Lines("Example-ByteSequence: "), "items"),
    shown("rfc9651", "3.3.6", "Example-Boolean: ", Form::Lines("Example-Boolean: "), "items"),
    shown("rfc9651", "3.3.7", "Example-Date: ", Form::Lines("Example-Date: "), "items"),
    shown("rfc9651", "3.3.8", "Example-DisplayString: ", Form::Lines("Example-DisplayString: "), "items"),
    shown("rfc8866", "5", "v=0", Form::Whole, "descriptions"),
    shown("rfc8839", "5.1", "a=candidate:2", Form::Folded("a="), "candidates"),
    shown("rfc8839", "5.2", "a=remote-candidates:1", ATTRIBUTE, "remote_candidates"),
    shown("rfc8839", "5.6", "a=ice-options:ice2", ATTRIBUTE, "options"),
    shown("rfc4585", "4.4", "a=rtcp-fb:96 nack", Form::Lines("a=rtcp-fb"), "feedback"),
    shown("rfc8285", "5", "a=extmap:1 ", ATTRIBUTE, "extensions"),
    shown("rfc8285", "5", "a=extmap:2/", ATTRIBUTE, "extensions"),
    shown("rfc8851", "11.2", "a=rid:0 send", Form::Lines("a=rid"), "restrictions"),
    shown("rfc8853", "4", "a=simulcast:", SIMULCAST, "streams"),
    shown("rfc8853", "4", "a=simulcast:", SIMULCAST, "streams"),
    shown("rfc8853", "4", "a=simulcast:", SIMULCAST, "streams"),
    shown("rfc8853", "4", "a=simulcast:", SIMULCAST, "streams"),
    shown("rfc8853", "5.6.1", "a=simulcast:", SIMULCAST, "streams"),
    shown("rfc3890", "6.7", "v=0", Form::Whole, "descriptions"),
    shown("rfc7064", "A", "| stun:example.org", Form::Rows("| stun"), "uris"),
    shown("rfc7065", "A", "| turn:example.org", Form::Rows("| turn"), "uris"),
    shown("rfc8827", "5", "a=identity:", Form::Folded("a=identity:"), "identities"),
];

/// The texts that a text shows, by our names for them, each with the section that shows it.
pub type Texts = Vec<(&'static str, Vec<(&'static str, String)>)>;

pub fn texts(name: &str, text: &mut Reading) -> Result<Texts> {
    let mut found: Texts = Vec::new();
    for own in SHOWN.iter().filter(|own| own.text == name) {
        let all = own.read(text)?;
        if !found.iter().any(|(name, _)| *name == own.name) {
            found.push((own.name, Vec::new()));
        }
        let known = found.iter_mut().find(|(name, _)| *name == own.name).map(|(_, all)| all);
        let known = known.context("it is there")?;
        for one in all {
            // A text can show the same again.
            if !known.iter().any(|(_, shown)| *shown == one) {
                known.push((own.section, one));
            }
        }
    }
    Ok(found)
}

impl Shown {
    fn read(&self, text: &mut Reading) -> Result<Vec<String>> {
        let Shown { section, line, form, .. } = self;
        let start = if let Form::Lines(start) | Form::Rows(start) = form { start } else { "" };
        let mut lines = text.example_lines(&format!("§{section}"), line, |line| line.starts_with(start))?;
        let ended = |lines: &[String]| lines.iter().map(|line| line.clone() + "\r\n").collect::<String>();
        match form {
            // "the backslash ("\") at the end of a line, the carriage return that follows, and whitespace shall be ignored" (RFC 8827, 5).
            Form::Folded(_) => lines = vec![lines.join(" ").replace("\\ ", "")],
            Form::Whole => lines = vec![ended(&lines)],
            Form::Message => lines = vec![ended(&lines) + "\r\n"],
            Form::Lines(_) | Form::Quoted | Form::Rows(_) => {}
        }
        let own = |line: &String| match form {
            Form::Lines(start) | Form::Folded(start) => line.strip_prefix(start).map(str::to_string),
            Form::Quoted => line.strip_prefix('"')?.strip_suffix('"').map(str::to_string),
            Form::Rows(_) => {
                let cells = line.strip_prefix('|')?.strip_suffix('|')?.split('|');
                Some(cells.map(str::trim).collect::<Vec<_>>().join("|"))
            }
            Form::Whole | Form::Message => Some(line.clone()),
        };
        let all: Option<Vec<String>> = lines.iter().map(own).collect();
        all.with_context(|| format!("§{section} has something else around `{line}`"))
    }
}

/// The texts that a text shows as a module.
pub fn module_of_texts(name: &str, texts: &Texts) -> (String, String) {
    let number = name.trim_start_matches("rfc");
    let mut body = String::new();
    for (name, all) in texts {
        let mut sections: Vec<&str> = all.iter().map(|(section, _)| *section).collect();
        sections.dedup();
        let places: Vec<String> = sections.iter().map(|own| format!("RFC {number}, {own}")).collect();
        let lines: Vec<String> = all.iter().map(|(_, own)| format!("  {}", string(own))).collect();
        body += &format!(
            "\n/-- (see {}) -/\ndef {name} : List String := [\n{}]\n",
            places.join("; "),
            lines.join(",\n")
        );
    }
    let about = format!("Texts that RFC {number} shows as examples.");
    let space = format!("Net.Examples.Rfc{number}");
    crate::lean::module(&format!("Examples/Rfc{number}"), &[], &about, &space, &[], &body)
}

/// A text as a string of Lean, each of its lines on a line.
fn string(text: &str) -> String {
    let inside = text.replace('\\', "\\\\").replace('"', "\\\"").replace("\r\n", "\\r\\n\\\n    ");
    format!("\"{}\"", inside.trim_end().trim_end_matches('\\'))
}

/// The rules of ABNF itself as they stand in their texts, each with an end behind every line, by the places that have them.
pub fn module_of_rules(rules: &[(String, Vec<String>)]) -> (String, String) {
    let mut body = String::new();
    let (mut places, mut all): (Vec<&str>, Vec<String>) = (Vec::new(), Vec::new());
    for (place, lines) in rules {
        if places.last() != Some(&place.as_str()) {
            places.push(place);
        }
        let own: String = lines.iter().map(|line| line.trim_end().to_string() + "\r\n").collect();
        all.push(format!(
            "  \"{}\"",
            own.replace('\\', "\\\\").replace('"', "\\\"").replace("\r\n", "\\r\\n")
        ));
    }
    body +=
        &format!("\n/-- ({}) -/\ndef rules : List String := [\n{}]\n", places.join("; "), all.join(",\n"));
    let about =
        "The rules of ABNF as their texts write them, with which the tests hold its grammar to itself.";
    crate::lean::module("Examples/Abnf", &[], about, "Net.Examples.Abnf", &[], &body)
}

/// Digits of bytes, or a number.
enum Value {
    Bytes(String),
    Number(u64),
}

/// A paragraph with such values, by its section and how it begins, and each of them by what stands before it, with our name for it. Nothing
/// stands before one when the paragraph is all digits, or when it begins with a line that only has a name. Where a line says how a value is
/// computed, `key = HKDF-Expand-Label(…)`, the value stands on the next one, `= 1f36…`, and the comment of ours says it too.
struct Printed {
    text: &'static str,
    section: &'static str,
    beginning: &'static str,
    values: &'static [(&'static str, &'static str)],
}

const fn printed(
    text: &'static str,
    section: &'static str,
    beginning: &'static str,
    values: &'static [(&'static str, &'static str)],
) -> Printed {
    Printed { text, section, beginning, values }
}

const PRINTED: [Printed; 38] = [
    printed("rfc8422", "5.1.1", "00 0A 00 06", &[("", "supported_groups")]),
    printed("rfc9846", "4.2.3", "CF 21 AD 74", &[("", "retry_random")]),
    printed("rfc9846", "4.2.3", "44 4F 57 4E 47 52 44 01", &[("", "downgrade_to_12")]),
    printed("rfc9846", "4.2.3", "44 4F 57 4E 47 52 44 00", &[("", "downgrade_below_12")]),
    printed("rfc9846", "4.5.2", "20202020", &[("", "signed_content")]),
    printed("rfc9001", "A.1", "client in:", &[("client in:", "client_in")]),
    printed("rfc9001", "A.1", "server in:", &[("server in:", "server_in")]),
    printed("rfc9001", "A.1", "quic key:", &[("quic key:", "quic_key")]),
    printed("rfc9001", "A.1", "quic iv:", &[("quic iv:", "quic_iv")]),
    printed("rfc9001", "A.1", "quic hp:", &[("quic hp:", "quic_hp")]),
    printed("rfc9001", "A.1", "initial_secret = HKDF", &[("initial_secret =", "initial_secret")]),
    printed("rfc9001", "A.1", "client_initial_secret", &[("", "client_initial_secret")]),
    printed("rfc9001", "A.1", "key = HKDF-Expand-Label(client", &[("key =", "client_initial_key")]),
    printed("rfc9001", "A.1", "iv  = HKDF-Expand-Label(client", &[("iv =", "client_initial_iv")]),
    printed("rfc9001", "A.1", "hp  = HKDF-Expand-Label(client", &[("hp =", "client_initial_hp")]),
    printed("rfc9001", "A.1", "server_initial_secret", &[("", "server_initial_secret")]),
    printed("rfc9001", "A.1", "key = HKDF-Expand-Label(server", &[("key =", "server_initial_key")]),
    printed("rfc9001", "A.1", "iv  = HKDF-Expand-Label(server", &[("iv =", "server_initial_iv")]),
    printed("rfc9001", "A.1", "hp  = HKDF-Expand-Label(server", &[("hp =", "server_initial_hp")]),
    printed("rfc9001", "A.2", "060040f1010000ed", &[("", "client_initial_payload")]),
    printed("rfc9001", "A.2", "c300000001088394", &[("", "client_initial_header")]),
    printed("rfc9001", "A.2", "sample = ", &[("sample =", "client_sample")]),
    printed("rfc9001", "A.2", "mask = ", &[("mask =", "client_mask")]),
    printed(
        "rfc9001",
        "A.2",
        "header[0] ^= ",
        &[
            ("header[0] ^=", "client_protected_first"),
            ("header[18..21] ^=", "client_protected_number"),
            ("header =", "client_protected_header"),
        ],
    ),
    printed("rfc9001", "A.2", "c000000001088394", &[("", "client_initial_packet")]),
    printed("rfc9001", "A.3", "02000000000600405a", &[("", "server_initial_payload")]),
    printed("rfc9001", "A.3", "c1000000010008f0", &[("", "server_initial_header")]),
    printed(
        "rfc9001",
        "A.3",
        "sample = ",
        &[("sample =", "server_sample"), ("mask =", "server_mask"), ("header =", "server_protected_header")],
    ),
    printed("rfc9001", "A.3", "cf000000010008f0", &[("", "server_initial_packet")]),
    printed("rfc9001", "A.4", "ff000000010008f0", &[("", "retry_packet")]),
    printed("rfc9001", "A.5", "secret", &[("", "short_secret")]),
    printed("rfc9001", "A.5", "key = ", &[("key =", "short_key")]),
    printed("rfc9001", "A.5", "iv  = ", &[("iv =", "short_iv")]),
    printed("rfc9001", "A.5", "hp  = ", &[("hp =", "short_hp")]),
    printed("rfc9001", "A.5", "ku  = ", &[("ku =", "short_next_secret")]),
    printed(
        "rfc9001",
        "A.5",
        "pn ",
        &[
            ("pn =", "short_packet_number"),
            ("nonce =", "short_nonce"),
            ("unprotected header =", "short_header"),
            ("payload plaintext =", "short_payload"),
            ("payload ciphertext =", "short_ciphertext"),
        ],
    ),
    printed(
        "rfc9001",
        "A.5",
        "sample = ",
        &[("sample =", "short_sample"), ("mask =", "short_mask"), ("header =", "short_protected_header")],
    ),
    printed("rfc9001", "A.5", "packet = ", &[("packet =", "short_packet")]),
];

/// RFC 9369 prints for version 2 of QUIC what RFC 9001 prints for version 1, in the same paragraphs. These words are other ones there.
const OF_VERSION_2: [(&str, &str); 8] = [
    ("quic key:", "quicv2 key:"),
    ("quic iv:", "quicv2 iv:"),
    ("quic hp:", "quicv2 hp:"),
    ("c300000001088394", "d36b3343cf088394"),
    ("c000000001088394", "d76b3343cf088394"),
    ("c1000000010008f0", "d16b3343cf0008f0"),
    ("cf000000010008f0", "dc6b3343cf0008f0"),
    ("ff000000010008f0", "cf6b3343cf0008f0"),
];

pub fn read(name: &str, text: &mut Reading) -> Result<Vec<Example>> {
    let (like, others) = if name == "rfc9369" { ("rfc9001", &OF_VERSION_2[..]) } else { (name, &[][..]) };
    let of =
        |words: &'static str| others.iter().find(|(old, _)| *old == words).map_or(words, |(_, new)| *new);
    let mut found = Vec::new();
    for own in PRINTED.iter().filter(|own| own.text == like) {
        let paragraph = text.example(&format!("§{}", own.section), of(own.beginning))?;
        let labels: Vec<&str> = own.values.iter().map(|(label, _)| of(label)).collect();
        found.extend(own.read(&paragraph, &labels).with_context(|| format!("§{}", own.section))?);
    }
    Ok(found)
}

impl Printed {
    /// The values of its paragraph, each with all of its lines, behind these labels.
    fn read(&self, paragraph: &Paragraph, labels: &[&str]) -> Result<Vec<Example>> {
        let lines = paragraph.lines.iter().map(|line| line.split_whitespace().collect::<Vec<_>>().join(" "));
        // A value goes on in the lines that name no other one. What stands before a line that begins with `=` is how it is computed.
        let mut all: Vec<(String, Vec<String>)> = Vec::new();
        for line in lines {
            match (line.find(['=', ':']), all.last_mut()) {
                (Some(0), Some((label, own))) if line.starts_with('=') => {
                    let before = own.last().filter(|before| Value::read(before).is_err());
                    ensure!(before.is_some(), "`{label}` has a value before `{line}`");
                    own.push(line[1..].trim().to_string());
                }
                (Some(end), _) => {
                    all.push((line[..=end].to_string(), vec![line[end + 1..].trim().to_string()]))
                }
                (None, Some((_, own))) => *own.last_mut().context("a name has something behind it")? += &line,
                (None, None) => all.push((String::new(), vec![line])),
            }
        }
        let own: Vec<&str> = all.iter().map(|(label, _)| label.as_str()).collect();
        ensure!(own == labels, "it has the values {own:?}, and not {labels:?}");
        let values = all.iter().zip(self.values);
        let one = |((_, own), (_, name)): (&(String, Vec<String>), &(&str, &'static str))| {
            let (value, how) = own.split_last().with_context(|| (*name).to_string())?;
            let value = Value::read(value).with_context(|| (*name).to_string())?;
            Ok(Example { section: self.section, name, how: how.join(" = "), value })
        };
        values.map(one).collect()
    }
}

impl Value {
    /// `4200bff4`, `00 0A 00 06`, or `654360564 (decimal)`
    fn read(own: &str) -> Result<Value> {
        if let Some(number) = own.strip_suffix(" (decimal)") {
            return Ok(Value::Number(number.parse()?));
        }
        let digits: String = own.split_whitespace().collect();
        if digits.is_empty() || digits.len() % 2 > 0 || !digits.bytes().all(|b| b.is_ascii_hexdigit()) {
            bail!("`{own}` are no bytes");
        }
        Ok(Value::Bytes(digits.to_lowercase()))
    }

    /// As Lean, with its type.
    fn lean(&self) -> String {
        match self {
            Value::Number(number) => format!("Nat := {number}"),
            Value::Bytes(digits) => {
                // Lines of 32 bytes, in groups of four digits.
                let groups: Vec<&[u8]> = digits.as_bytes().chunks(4).collect();
                let shown = |line: &[&[u8]]| String::from_utf8_lossy(&line.join(&b' ')).into_owned();
                let lines: Vec<String> = groups.chunks(16).map(shown).collect();
                format!("Bytes := hex \"\n  {}\"", lines.join("\n  "))
            }
        }
    }
}

/// The examples of a text as a module.
pub fn module(name: &str, examples: &[Example]) -> (String, String) {
    let number = name.trim_start_matches("rfc");
    let mut body = String::new();
    for Example { section, name, how, value } in examples {
        let how = if how.is_empty() { String::new() } else { format!(": `{how}`") };
        let doc = comment(&format!("(see RFC {number}, {section}){how}"), 0);
        body += &format!("\n{doc}def {name} : {}\n", value.lean());
    }
    let imports = ["Compression.Bytes", "Net.Wire.Part"].map(str::to_string);
    let about = format!("Bytes that RFC {number} prints as examples.");
    let space = format!("Net.Examples.Rfc{number}");
    crate::lean::module(
        &format!("Examples/Rfc{number}"),
        &imports,
        &about,
        &space,
        &["Compression (hex)"],
        &body,
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 069 FR2: texts that a grammar gives are read in every form in which an RFC shows them, and written as strings of Lean.
    #[test]
    fn shown_texts_are_read() {
        let text = "\n1.  A\n\n   As in:\n\n   F: \"a\"  ; one\n   F: b\\c\n   This is all.\n\n   \"x ,\"\n   \"\"\n\n   a=one\n      two\n";
        let of = |line: &'static str, form: Form| {
            shown("rfc1", "1", line, form, "own").read(&mut Reading::new(text))
        };
        assert_eq!(of("F: ", Form::Lines("F: ")).unwrap(), ["\"a\"", "b\\c"]);
        assert_eq!(of("\"x", Form::Quoted).unwrap(), ["x ,", ""]);
        assert_eq!(of("a=", Form::Folded("a=")).unwrap(), ["one two"]);
        assert_eq!(of("a=", Form::Whole).unwrap(), ["a=one\r\ntwo\r\n"]);
        assert_eq!(of("a=", Form::Message).unwrap(), ["a=one\r\ntwo\r\n\r\n"]);
        assert!(of("F: ", Form::Quoted).is_err() && of("G: ", ALL).is_err());
        assert_eq!(string("b\\\"c"), "\"b\\\\\\\"c\"");
        assert_eq!(string("a\r\nb\r\n"), "\"a\\r\\n\\\n    b\\r\\n\"");
    }

    /// spec 069 FR2: what a text prints is read with all of its lines, bytes and numbers, and anything else is refused.
    #[test]
    fn printed_values_are_read() {
        let of = |own: &Printed, lines: &str| {
            let text = format!("\n1.  A\n\n{lines}");
            let labels: Vec<&str> = own.values.iter().map(|(label, _)| *label).collect();
            own.read(&Reading::new(&text).example("§1", "").unwrap(), &labels)
        };
        let digits = printed("rfc8422", "5.1.1", "", &[("", "own")]);
        let (path, lean) = module("rfc8422", &of(&digits, "   00 0A 00 06\n   00 04\n").unwrap());
        assert_eq!(path, "Examples/Rfc8422.lean");
        assert!(
            lean.contains("/-- (see RFC 8422, 5.1.1) -/\ndef own : Bytes := hex \"\n  000a 0006 0004\"\n"),
            "{lean}"
        );
        for lines in ["   00 0A\n   00 0\n", "   00 0A\n   = 00 04\n", "   00 0A\n   0x 04\n"] {
            assert!(of(&digits, lines).is_err(), "{lines}");
        }
        let named = printed("rfc8422", "5.1.1", "", &[("pn =", "number"), ("key =", "key")]);
        let found = of(&named, "   pn  = 654360564 (decimal)\n   key = 0102\n         0304\n").unwrap();
        let found: Vec<_> = found.iter().map(|own| (own.name, own.value.lean())).collect();
        let key = "Bytes := hex \"\n  0102 0304\"".to_string();
        assert_eq!(found, [("number", "Nat := 654360564".to_string()), ("key", key.clone())]);
        // How a value is computed stands before it, and its name on a line of its own.
        for (label, lines) in [
            ("key =", "   key = F(a, 4)\n       = 0102\n         0304\n"),
            ("", "   key\n       = F(a, 4)\n       = 01020304\n"),
        ] {
            let values: &'static [(&str, &str)] =
                if label.is_empty() { &[("", "key")] } else { &[("key =", "key")] };
            let found = of(&printed("rfc8422", "5.1.1", "", values), lines).unwrap();
            assert_eq!(found[0].value.lean(), key, "{lines}");
            let how = if label.is_empty() { "key = F(a, 4)" } else { "F(a, 4)" };
            let (_, lean) = module("rfc8422", &found);
            assert!(lean.contains(&format!("/-- (see RFC 8422, 5.1.1): `{how}` -/\n")), "{lean}");
        }
        for lines in
            ["   pn  = 1 (decimal)\n", "   key = 0102\n   pn  = 1 (decimal)\n", "   pn  =\n   key = 01\n"]
        {
            assert!(of(&named, lines).is_err(), "{lines}");
        }
    }
}
