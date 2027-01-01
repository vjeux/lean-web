//! The structures of TLS's presentation language as Lean (spec 069 FR1, FR2, FR10): for each a type, and how its values are written
//! (`Net.Codec`). An RFC can restate what another one defines, and add to it: new elements of an enumeration, or new cases of a
//! variant. So what several texts say of one name is put together, and refused where they contradict each other.

mod sentences;
mod world;
mod write;

use std::borrow::Borrow;
use std::fmt;
use std::sync::Arc;

use anyhow::{Context as _, Result, ensure};
use rfc_text::presentation::{Member, Placed};
use rfc_text::reading::Reading;

use self::world::{World, code, places};
use self::write::Writer;
use crate::codes::{self, Codes};
use crate::examples::{self, Example};
use crate::lean::{Files, listed};
use crate::whole;

/// Where the definitions of a text go: the namespace in `Net`, and for those of the section that shows how the language is written, another.
pub struct Source {
    pub text: &'static str,
    pub space: &'static str,
    examples: Option<(&'static str, &'static str)>,
}

const fn source(text: &'static str, space: &'static str) -> Source {
    Source { text, space, examples: None }
}

/// The texts, those first whose names are used where several have one for the same number.
pub const SOURCES: [Source; 34] = [
    Source { text: "rfc9846", space: "Tls13", examples: Some(("3.", "Examples13")) },
    source("rfc8879", "Tls13"),
    source("rfc9345", "Tls13"),
    source("rfc8734", "Tls13"),
    source("rfc10024", "Tls13"),
    source("tls-mlkem", "Tls13"),
    source("tls-mldsa", "Tls13"),
    source("rfc8998", "Tls13"),
    source("tls-trust-anchor-ids", "Tls13"),
    Source { text: "rfc5246", space: "Tls12", examples: Some(("4.", "Examples12")) },
    source("rfc5077", "Tls12"),
    source("rfc5288", "Tls12"),
    source("rfc5289", "Tls12"),
    source("rfc7905", "Tls12"),
    source("rfc8422", "Tls12"),
    source("rfc4279", "Tls12"),
    source("rfc5489", "Tls12"),
    source("rfc6066", "Tls"),
    source("rfc7301", "Tls"),
    source("rfc7685", "Tls"),
    source("rfc5746", "Tls"),
    source("rfc7627", "Tls"),
    source("rfc7366", "Tls"),
    source("rfc5764", "Tls"),
    source("rfc7714", "Tls"),
    source("rfc8449", "Tls"),
    source("rfc9001", "Tls"),
    source("rfc9369", "Tls"),
    source("rfc9147", "Dtls13"),
    source("rfc6347", "Dtls12"),
    source("rfc9849", "Ech"),
    source("rfc6962", "Ct"),
    source("rfc9162", "Ct2"),
    source("rfc7919", "Tls"),
];

/// The namespaces in which each looks for a name that it has not.
const SPACES: [(&str, &[&str], &str); 10] = [
    (
        "Tls",
        &[],
        "What the versions of TLS share: the codes of IANA's registries, and structures that are the same in all of them.",
    ),
    ("Tls12", &["Tls"], "The structures of TLS 1.2 (RFC 5246), with those that later RFCs add."),
    ("Tls13", &["Tls"], "The structures of TLS 1.3 (RFC 9846), with those that other RFCs add."),
    ("Dtls12", &["Tls12", "Tls"], "The structures of DTLS 1.2 (RFC 6347)."),
    ("Dtls13", &["Tls13", "Tls"], "The structures of DTLS 1.3 (RFC 9147)."),
    ("Ech", &["Tls13", "Tls"], "The structures of Encrypted Client Hello (RFC 9849)."),
    ("Ct", &["Tls12", "Tls"], "The structures of Certificate Transparency (RFC 6962)."),
    ("Ct2", &["Tls"], "The structures of Certificate Transparency, version 2 (RFC 9162)."),
    (
        "Examples12",
        &["Tls12", "Tls"],
        "The examples with which RFC 5246 shows how its structures are written (4).",
    ),
    ("Examples13", &["Tls"], "The examples with which RFC 9846 shows how its structures are written (3)."),
];

/// Texts whose enumerations are their own and no registry of TLS's.
const OWN_CODES: [&str; 2] = ["rfc6962", "rfc9162"];

/// What is no example among those that show how the language is written (RFC 5246, 4.7).
const USED: &str = "DigitallySigned";

/// Structures of a text that add to those of another namespace.
const MOVED: [(&str, &str, &str); 1] = [("rfc6066", "Handshake", "Tls12")];

/// Types whose values are named one by one, some of them outside of an enumeration: `CipherSuite TLS_SM4_GCM_SM3 = { 0x00, 0xC6 };`.
const CODES: [&str; 4] = ["CipherSuite", "SRTPProtectionProfile", "SignatureScheme", "NamedGroup"];

/// Sections with definitions that nothing here uses, each with the reason.
const LEFT_OUT: [(&str, &str, &str); 2] = [
    (
        "rfc5246",
        "§E.2",
        "the first message of a client that also speaks SSL 2.0, which none does any more (RFC 6176)",
    ),
    (
        "rfc7366",
        "§3",
        "the records of RFC 5246 and RFC 6347 once more, with the MAC behind what is encrypted: `Net.Tls12.Direction.protectFirst`",
    ),
];

/// Paragraphs that define nothing, each with the reason.
const SHOWN: [(&str, &str, &str, &str); 9] = [
    ("rfc9846", "§3.5", "enum { e1(v1), e2(v2), ... , en(vn) [[, (n)]] } Te;", HOW),
    ("rfc9846", "§3.6", "struct { T1 f1; T2 f2; ... Tn fn; } T;", HOW),
    ("rfc9846", "§3.7", "struct { T1 f1 = 8; /* T.f1 must always be 8 */ T2 f2; } T;", HOW),
    (
        "rfc9846",
        "§3.8",
        "struct { T1 f1; T2 f2; .... Tn fn; select (E) { case e1: Te1 [[fe1]]; case e2: Te2 [[fe2]]; .... case en: Ten [[fen]]; }; \
         } Tv;",
        HOW,
    ),
    ("rfc9846", "§B.4", "CipherSuite TLS_AEAD_HASH = VALUE;", HOW),
    ("rfc5246", "§4.5", "enum { e1(v1), e2(v2), ... , en(vn) [[, (n)]] } Te;", HOW),
    (
        "rfc5246",
        "§4.6.1",
        "struct { T1 f1; T2 f2; .... Tn fn; select (E) { case e1: Te1; case e2: Te2; case e3: case e4: Te3; .... case en: Ten; } \
         [[fv]]; } [[Tv]];",
        HOW,
    ),
    (
        "rfc5246",
        "§6.1",
        "/* The algorithms specified in CompressionMethod, PRFAlgorithm, BulkCipherAlgorithm, and MACAlgorithm may be added to. */",
        "it only says that there can be others",
    ),
    (
        "rfc5246",
        "§A.6",
        "/* Other values may be added to the algorithms specified in CompressionMethod, PRFAlgorithm, BulkCipherAlgorithm, and \
         MACAlgorithm. */",
        "it only says that there can be others",
    ),
];

/// The language says of itself how something is written.
const HOW: &str = "it shows how something is written, with other words in the place of these";

/// A structure that another text calls by this name and that none defines (RFC 6347, 4.3.1).
const NOWHERE: &str = "CipherSpec";

/// The definition behind which its section has formulas, which say what is in it.
const FORMULAS: [(&str, &str, &str); 1] = [("rfc8422", "5.4", "Signature")];

/// Definitions that lack a field which the same one has in another section, and what the library says of it. They are taken from there.
const LACKING: [(&str, &str, &str, &str, &str); 1] = [(
    "rfc5246",
    "A.4.2",
    "CertificateRequest",
    "supported_signature_algorithms",
    "A.4.2 has `supported_signature_algorithms` by erratum 1585 and erratum 2864.",
)];

/// A copy of a structure, in an appendix that has all of them once more, in which one name is another one.
struct Copy {
    text: &'static str,
    section: &'static str,
    /// The structure, as the copy calls it.
    of: &'static str,
    /// The name in the copy, and the one in the section that defines the structure. All else has to be the same.
    there: &'static str,
    name: &'static str,
}

/// They have a page in `docs/spec-issues/`: `tls-name-of-a-public-value` and `dtls-name-of-the-handshake`.
const COPIES: [Copy; 2] = [
    Copy {
        text: "rfc5246",
        section: "A.4.3",
        of: "ClientDiffieHellmanPublic",
        there: "DH_Yc",
        name: "dh_Yc",
    },
    Copy { text: "rfc9147", section: "A.2", of: "Handshake", there: "Handshake", name: "DTLSHandshake" },
];

/// Structures without a name, each with what the text calls it: "the general structure for the premaster secrets".
const UNNAMED: [(&str, &str, &str); 2] =
    [("rfc4279", "2", "PskPremasterSecret"), ("rfc5489", "2", "PskPremasterSecret")];

/// Fields that other structures name as if they were types: `case key_sha1_hash: SHA1Hash;` (RFC 6066, 6).
const TYPES_OF_FIELDS: [(&str, &str, &str); 1] = [("Tls", "URLAndHash", "SHA1Hash")];

/// What a text says: its definitions by section, and what stands elsewhere.
pub struct Said {
    blocks: Vec<(String, Arc<Vec<Placed>>)>,
    codes: Codes,
    /// What stands in the holes of the sentences about structures.
    values: Vec<Vec<String>>,
    examples: Vec<Example>,
    /// The sections with something else in them that nobody has read yet.
    /// The corrections with which it is read, as the library names them.
    corrections: Vec<String>,
}

/// What was read and written.
#[derive(Clone, Copy, Debug, Default)]
pub struct Count {
    read: usize,
    types: usize,
    enumerations: usize,
    codes: usize,
    /// How many of them are copies that have another name in them.
    copies: usize,
}

impl fmt::Display for Count {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Count { read, types, enumerations, codes, copies } = self;
        let texts = SOURCES.len();
        write!(f, "TLS's language: {read} definitions in {texts} texts are ")?;
        write!(f, "{types} types and {enumerations} enumerations with {codes} names; ")?;
        write!(f, "{copies} are copies in which one name is another one")
    }
}

/// What the library calls a text: `RFC 9846`, and a draft by its name without the version.
fn cited(text: &str) -> String {
    match text.strip_prefix("rfc") {
        Some(number) => format!("RFC {number}"),
        None => format!("draft-ietf-{text}"),
    }
}

pub fn read(source: &Source, text: &mut Reading, corrections: &[String]) -> Result<Said> {
    for (_, section, why) in LEFT_OUT.iter().filter(|(of, ..)| *of == source.text) {
        text.skip_section(section, why)?;
    }
    // What looks like a definition is left out before they are read.
    let shown = SHOWN.iter().filter(|(of, ..)| *of == source.text);
    let (before, behind): (Vec<_>, Vec<_>) = shown.partition(|(.., why)| *why == HOW);
    before.iter().try_for_each(|(_, section, words, why)| text.leave(section, words, why))?;
    let blocks = text.definitions()?;
    behind.iter().try_for_each(|(_, section, words, why)| text.leave(section, words, why))?;
    let codes = Codes::read(source.text, text)?;
    let values = sentences::read(source.text, text)?;
    let examples = examples::read(source.text, text)?;
    let own = blocks.iter().map(|(section, _)| section).chain(codes.all.iter().map(|own| &own.section));
    whole::check(source.text, text, own)?;
    // Its other parts are read later, and `gen --check` asks for none of them.
    text.ask_for_no_more();
    Ok(Said { blocks, codes, values, examples, corrections: corrections.to_vec() })
}

/// The modules, each with its path, from what the texts say in the order of `SOURCES`. When others are expected, the first that differs is
/// the last one.
pub fn files<T: Borrow<Said>>(all: &[T], expected: Option<&Files>) -> Result<(Files, Count)> {
    let world = world(all)?;
    let mut writer = Writer::new(&world);
    let mut files = Vec::new();
    for (space, bases, about) in SPACES {
        let body = writer.space(space)?;
        let mut imports = vec!["Net.Wire.Part".to_string()];
        imports.extend(bases.iter().map(|base| format!("Net.Gen.Tls.{base}")));
        imports.sort_unstable();
        let path = format!("Tls/{space}");
        let mut about = about.to_string();
        for (source, said) in SOURCES.iter().zip(all).filter(|(source, _)| source.space == space) {
            let corrections = &said.borrow().corrections;
            if !corrections.is_empty() {
                about += &format!(" {} is read with {}.", cited(source.text), listed(corrections));
            }
        }
        files.push(crate::lean::module(&path, &imports, &about, &format!("Net.{space}"), bases, &body));
        if expected.is_some_and(|expected| expected[..files.len()] != files) {
            break;
        }
    }
    let examples = SOURCES.iter().zip(all.iter().map(|said| &said.borrow().examples));
    let examples = examples.filter(|(_, examples)| !examples.is_empty());
    files.extend(examples.map(|(source, examples)| examples::module(source.text, examples)));
    Ok((files, writer.count))
}

/// What the texts define.
fn world<T: Borrow<Said>>(all: &[T]) -> Result<World> {
    let mut world = World::default();
    let mut found = Vec::new();
    for (i, (said, source)) in all.iter().zip(&SOURCES).enumerate() {
        let of_section =
            |(section, blocks): &'_ (String, Arc<Vec<Placed>>)| (section.clone(), blocks.clone());
        for (section, blocks) in said.borrow().blocks.iter().map(of_section) {
            let at = || format!("{}, {section}", source.text);
            for Placed { block, .. } in blocks.iter() {
                for member in &block.members {
                    found.extend(world.define(i, &section, member).with_context(at)?);
                }
                if !block.rest.trim().is_empty() {
                    let rest = block.rest.split_whitespace().collect::<Vec<_>>().join(" ");
                    let last = block.members.last().and_then(Member::name).unwrap_or_default();
                    let is_read = FORMULAS.contains(&(source.text, section.as_str(), last));
                    let own = is_read.then(|| world.definitions.get_mut(&(source.space, last.to_string())));
                    let own = own.flatten().with_context(|| format!("{}: nobody reads `{rest}`", at()))?;
                    own.comments.push(rest);
                }
            }
        }
    }
    for (i, said) in all.iter().enumerate() {
        let alone = |own: &codes::Said| {
            (own.of.to_string(), code(&own.name, own.value, own.comments.clone(), places(i, &own.section)))
        };
        found.extend(said.borrow().codes.all.iter().map(alone));
    }
    let notes = all.iter().flat_map(|said| &said.borrow().codes.notes);
    world.add_codes(found, notes.map(|note| (note.of.to_string(), note.text.clone())))?;
    let values =
        all.iter().enumerate().flat_map(|(i, said)| said.borrow().values.iter().map(move |own| (i, own)));
    sentences::add(&mut world, &values.collect::<Vec<_>>())?;
    ensure!(world.copies == COPIES.len(), "{} copies have another name in them", world.copies);
    world.finish()?;
    Ok(world)
}
