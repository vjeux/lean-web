//! The packets and frames of QUIC, HTTP/2 and HTTP/3, the capsules of HTTP, and WebTransport, which RFCs and drafts draw in QUIC's notation
//! (spec 069 FR1, FR2, FR8, FR9, FR15). The notation says how long a field is, but not which field says how long another one is, nor when an optional one is
//! there: "The purpose of this format is to summarize, not define, protocol elements" (RFC 9000, 1.3). Sentences say it, and each of
//! them is found in its text and quoted where it is used (`sentences`).

mod drawn;
mod frames;
pub mod items;
mod packet;
mod sentences;

use std::borrow::Borrow;
use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, ensure};
use rfc_text::layouts::{Field, Structure};
use rfc_text::phrases::number;
use rfc_text::reading::Reading;

use self::items::Item;
use self::packet::{Filled, Other, Others, Packet};
use self::sentences::{Says, Sentence};
use crate::layout::Shape;
use crate::lean::{self, Files};
use crate::whole;

/// The texts, each with the namespace for what it draws.
pub const SOURCES: [(&str, &str); 19] = [
    ("rfc8999", "Quic.Invariants"),
    ("rfc9000", "Quic"),
    ("rfc9221", "Quic"),
    ("rfc9287", "Quic"),
    ("rfc9368", "Quic"),
    ("rfc9001", "Quic.Protected"),
    ("rfc9113", "Http2"),
    ("rfc9114", "Http3"),
    ("rfc9218", "Http3"),
    ("rfc9412", "Http3"),
    ("rfc9297", "Http"),
    ("webtrans-http3", "WebTransport"),
    ("webtrans-http2", "WebTransport"),
    ("rfc9260", "Sctp"),
    ("rfc3758", "Sctp"),
    ("rfc5061", "Sctp"),
    ("rfc6525", "Sctp"),
    ("rfc8260", "Sctp"),
    ("rfc8832", "Dcep"),
];

/// The texts that draw their fields below a ruler of bits.
const RULED: [&str; 6] = ["rfc9260", "rfc3758", "rfc5061", "rfc6525", "rfc8260", "rfc8832"];

/// Structures that say in their name where they belong. There they are called without that.
const PREFIXES: [(&str, &str); 2] = [("HTTP/2 ", "Http2"), ("HTTP/3 ", "Http3")];

/// The namespaces, each with its module and what it has.
const SPACES: [(&str, &str, &str); 9] = [
    ("Quic.Invariants", "QuicInvariants", "What packets of every version of QUIC have (RFC 8999)."),
    ("Quic", "Quic", "The packets and frames of QUIC version 1 (RFC 9000), with those that other RFCs add."),
    (
        "Quic.Protected",
        "QuicProtected",
        "Packets of QUIC as RFC 9001 sees them: where the bytes are that protect a header, and what the tag of a Retry packet is \
         computed from.",
    ),
    ("Http2", "Http2", "The frames of HTTP/2 (RFC 9113), with the one that RFC 9218 adds."),
    ("Http3", "Http3", "The frames of HTTP/3 (RFC 9114), with those that RFC 9218 and RFC 9412 add."),
    ("Http", "Capsules", "The capsules that a stream of any version of HTTP can have (RFC 9297)."),
    (
        "WebTransport",
        "WebTransport",
        "The streams and capsules of WebTransport over HTTP/3 and over HTTP/2 (draft-ietf-webtrans-http3, draft-ietf-webtrans-http2).",
    ),
    (
        "Sctp",
        "Sctp",
        "The packets, chunks, parameters and error causes of SCTP (RFC 9260), with those that RFC 3758, RFC 5061, RFC 6525 and RFC 8260 add.",
    ),
    ("Dcep", "Dcep", "The messages with which a data channel is opened (RFC 8832)."),
];

/// A structure that a text shows once more and that another namespace has: the text, its name there, and the namespace and the name of the
/// other one.
const ELSEWHERE: [(&str, &str, &str, &str); 1] =
    [("webtrans-http2", "DATAGRAM Capsule", "Http", "Datagram Capsule")];

/// Structures of which no sentence says how long their fields are: `Label Length` stands before `Label`.
const LENGTHS_BY_NAME: [(&str, &str); 1] = [("webtrans-http3", "WebTransport Exporter Context")];

/// Structures that are none of a packet: those that show how the notation is written, and the one that says what every frame of QUIC
/// begins with, which is one of all kinds of them.
const SHOWN: [(&str, &str); 3] = [
    (
        "rfc8999",
        "Example Structure { One-bit Field (1), 7-bit Field with Fixed Value (7) = 61, Arbitrary-Length Field (..), \
         Variable-Length Field (8..24), Repeated Field (8) ..., }",
    ),
    (
        "rfc9000",
        "Example Structure { One-bit Field (1), 7-bit Field with Fixed Value (7) = 61, Field with Variable-Length Integer (i), \
         Arbitrary-Length Field (..), Variable-Length Field (8..24), Field With Minimum Length (16..), Field With Maximum Length \
         (..128), [Optional Field (64)], Repeated Field (8) ..., }",
    ),
    ("rfc9000", "Frame { Frame Type (i), Type-Dependent Fields (..), }"),
];

/// What the frames of all kinds are together.
const ANY_FRAME: &str = "Frame";

/// Names that a text has for a field, and what the sentences call it.
const CALLED: [(&str, &str, &str); 7] = [
    ("rfc9001", "DCID Len", "Destination Connection ID Length"),
    ("rfc9001", "SCID Len", "Source Connection ID Length"),
    ("rfc9001", "ODCID Length", "Original Destination Connection ID Length"),
    ("rfc9113", "Unused Flag", "Unused Flags"),
    ("rfc9297", "Length", "Capsule Length"),
    ("webtrans-http3", "Length", "Capsule Length"),
    ("webtrans-http2", "Length", "Capsule Length"),
];

/// What RFC 9001 calls three fields that are one after the other, and that only comments tell apart.
const IN_PARTS: &str = "Protected Payload";

/// A field with the name of a structure that is not read as one: the frames of a packet are encrypted in it.
const ENCRYPTED: &str = "Packet Payload";

/// Sections whose tables somebody else reads (`crate::registries`).
const READ_BY_OTHERS: [(&str, &str); 1] = [("rfc9000", "17.2")];

/// Texts whose items stand beside no field: HTTP/2's, where marks say which Lean does what each of them asks, and the one of addresses that
/// change, which is left out but for the numbers of its parameters.
const WITHOUT_ITEMS: [&str; 3] = ["rfc9113", "rfc9218", "rfc5061"];

/// What a frame ends with that says nothing, and that is not there when nobody gives it.
const PADDING: &str = "Padding";

/// What a text says: its structures by section, what stands in the holes of the sentences, and its items about fields.
pub struct Said {
    structures: Vec<(String, Vec<Structure>)>,
    values: Vec<Vec<String>>,
    items: Vec<Item>,
}

pub fn read(name: &str, text: &mut Reading) -> Result<Said> {
    let mut structures = text.structures()?;
    if RULED.contains(&name) {
        ensure!(structures.is_empty(), "it draws its fields in two ways");
        structures = drawn::structures(name, &text.drawings()?)?;
    }
    let sentences = sentences::all()?;
    let of_text = || sentences.iter().filter(|own| own.place.text == name);
    let of = |own: &Sentence| text.says(&format!("§{}", own.place.section), &own.words);
    let values: Vec<Vec<String>> = of_text().map(of).collect::<Result<_>>()?;
    // What a name stands for is said once, and everything that is called so has that number.
    let fields = structures.iter_mut().flat_map(|(_, all)| all).flat_map(|own| &mut own.fields);
    for value in fields.filter_map(|field| field.value.as_mut()) {
        let is_it =
            |own: &Sentence| matches!((&own.says, &value.name), (Says::Name(own), Some(name)) if own == name);
        if let Some((_, values)) = of_text().zip(&values).find(|(own, _)| is_it(own)) {
            value.first = number(values.first().context("a name without its number")?)?;
        }
    }
    let of_sentences = of_text().map(|own| &own.place.section);
    whole::check(name, text, structures.iter().map(|(section, _)| section).chain(of_sentences))?;
    // Who quotes from a section cites it, and so says that its tables, formulas and steps are done too.
    let mut items = Vec::new();
    let all = items::of(name, text.sections(), &structures);
    for own in all.into_iter().filter(|_| !WITHOUT_ITEMS.contains(&name)) {
        let is_read = READ_BY_OTHERS.contains(&(name, &own.section))
            || text.unread_constructs(&format!("§{}", own.section))?.is_empty();
        items.extend(is_read.then_some(own));
    }
    text.ask_for_no_more();
    Ok(Said { structures, values, items })
}

/// What was read, in words.
pub fn count(all: &[Said]) -> String {
    let structures: usize = all.iter().flat_map(|said| &said.structures).map(|(_, own)| own.len()).sum();
    let sentences: usize = all.iter().map(|said| said.values.len()).sum();
    let items: usize = all.iter().map(|said| said.items.len()).sum();
    format!(
        "QUIC's notation, and fields below a ruler of bits: {structures} structures in {} texts, with {sentences} sentences and {items} items about their fields",
        all.len()
    )
}

/// `RFC 9000`, and a draft by its name without the version.
fn cited(text: &str) -> String {
    text.strip_prefix("rfc").map_or_else(|| format!("draft-ietf-{text}"), |number| format!("RFC {number}"))
}

/// `RFC 9000, 17.2.2`, and `see RFC 9000, 17.2` for a section that says more, so that nobody takes it for done.
fn at(text: &str, section: &str) -> String {
    let see = if whole::has(text, section) { "" } else { "see " };
    format!("{see}{}, {section}", cited(text))
}

/// `NEW_CONNECTION_ID Frame` is `NewConnectionIdFrame`, and `1-RTT Packet` is `OneRttPacket`.
fn camel(own: &str) -> String {
    let words = own.split([' ', '_', '-', '/']).filter(|word| !word.is_empty()).map(|word| match word {
        "0" => "Zero".to_string(),
        "1" => "One".to_string(),
        // `Out of Resource` is `OutOfResource`.
        _ if word.chars().any(|c| c.is_ascii_lowercase()) => word[..1].to_uppercase() + &word[1..],
        _ => word[..1].to_string() + &word[1..].to_lowercase(),
    });
    words.collect()
}

/// The namespace of a structure, and its name there.
fn placed<'a>(space: &'static str, own: &'a str) -> (&'static str, &'a str) {
    let mut prefixes = PREFIXES.iter();
    prefixes.find_map(|(prefix, space)| Some((*space, own.strip_prefix(prefix)?))).unwrap_or((space, own))
}

/// The structures of all texts, by their namespaces, but for those that only show something, each of which has to be there.
fn packets<'a, T: Borrow<Said>>(
    all: &'a [T],
    sentences: &'a [Sentence],
    only_shown: &[(&str, &str)],
) -> Result<BTreeMap<&'static str, Vec<Packet<'a>>>> {
    let mut filled: Filled = Vec::new();
    for ((text, _), said) in SOURCES.iter().zip(all) {
        let own = sentences.iter().filter(|own| own.place.text == *text);
        filled.extend(own.zip(said.borrow().values.iter().map(Vec::as_slice)));
    }
    ensure!(filled.len() == sentences.len(), "a sentence is in a text that nobody reads");
    let mut found: BTreeMap<&str, Vec<Packet>> = BTreeMap::new();
    let mut shown = 0;
    for ((text, space), said) in SOURCES.iter().zip(all) {
        for (section, structures) in &said.borrow().structures {
            for drawn in structures {
                if only_shown.contains(&(*text, &drawn.print().join(" "))) {
                    shown += 1;
                    continue;
                }
                let elsewhere = ELSEWHERE.iter().find(|own| own.0 == *text && own.1 == drawn.name);
                let (space, own) = elsewhere.map_or_else(|| placed(space, &drawn.name), |own| (own.2, own.3));
                // What several texts have stands once.
                let known = found.get_mut(space).and_then(|all| all.iter_mut().find(|one| one.called == own));
                if let Some(known) = known {
                    let says = |own: &Structure| own.fields.iter().map(Field::said).collect::<Vec<_>>();
                    let is_same = says(known.drawn) == says(drawn) && known.text != *text;
                    ensure!(is_same, "{} is another one in {} and in {text}", drawn.name, known.text);
                    known.is_in(text, section);
                    continue;
                }
                ensure!(elsewhere.is_none(), "{space} has no {own}");
                let of_text = said.borrow().structures.iter().flat_map(|(_, own)| own);
                let of_text = (&of_text.collect::<Vec<_>>()[..], &said.borrow().items[..]);
                let packet = Packet::new((text, section, drawn), own, &filled, of_text)?;
                found.entry(space).or_default().push(packet);
            }
        }
    }
    ensure!(shown == only_shown.len(), "a structure that only shows something is another one");
    let is_used = |own: &Sentence| found.values().flatten().any(|packet| packet.uses(own));
    if let Some(unused) = sentences.iter().find(|own| !is_used(own)) {
        anyhow::bail!("no structure has the field of {unused:?}");
    }
    Ok(found)
}

/// The modules, each with its path. When `is_shown` is false, the comments do not show how the texts draw what is written: then a change
/// of a drawing is only seen in what is made of it.
pub fn files<T: Borrow<Said>>(all: &[T], is_shown: bool) -> Result<Files> {
    let sentences = sentences::all()?;
    let packets = packets(all, &sentences, &SHOWN)?;
    let mut files = Vec::new();
    for (space, module, about) in SPACES {
        let own = packets.get(space).with_context(|| format!("{space} is empty"))?;
        // What stands in another namespace is one of the frames or capsules here all the same.
        let mut imports = vec!["Net.Wire.VarInt".to_string()];
        let mut elsewhere = Vec::new();
        for (text, _, other, name) in ELSEWHERE {
            if SOURCES.contains(&(text, space)) {
                let found = packets[other].iter().find(|packet| packet.called == name);
                elsewhere.push((other, found.with_context(|| format!("{other} has no {name}"))?));
                let (_, module, _) = SPACES.iter().find(|own| own.0 == other).context("no such namespace")?;
                imports.insert(0, format!("Net.Gen.Packets.{module}"));
            }
        }
        let body = body(space, own, &elsewhere, is_shown).with_context(|| space.to_string())?;
        files.push(lean::module(
            &format!("Packets/{module}"),
            &imports,
            about,
            &format!("Net.{space}"),
            &[],
            &body,
        ));
    }
    Ok(files)
}

/// The structures of a namespace, each behind those that it uses, with all its frames as one type. `elsewhere` are frames that stand in another
/// namespace.
fn body(space: &str, packets: &[Packet], elsewhere: &[(&str, &Packet)], is_shown: bool) -> Result<String> {
    let other = |path: &str, bytes| Other { path: path.into(), bytes, shape: Shape::Codec };
    let of = |packet: &Packet| (packet.called.to_string(), other(&packet.name, packet.fixed()));
    let mut others: Others = packets.iter().map(of).collect();
    // The structures whose bytes another one counts, and which do not always have as many.
    let counted = packets.iter().filter(|packet| packet.counts_all()).flat_map(|packet| packet.used(&others));
    let counted: BTreeSet<String> =
        counted.filter(|own| others.get(own).is_some_and(|own| own.bytes.is_none())).collect();
    let mut frames = frames::Frames::of(space, packets, elsewhere)?;
    others.extend(frames.iter().map(|own| (own.name().to_string(), other(&camel(own.name()), None))));
    let mut body = String::new();
    let mut shapes: BTreeMap<String, Shape> = BTreeMap::new();
    let mut waiting: Vec<&Packet> = packets.iter().collect();
    while !waiting.is_empty() || !frames.is_empty() {
        let is_ready = |packet: &&Packet| packet.used(&others).iter().all(|own| shapes.contains_key(own));
        let (name, shape) = if let Some(next) = waiting.iter().position(is_ready) {
            let packet = waiting.remove(next);
            let own = || format!("{}, {}: {}", packet.text, packet.section, packet.drawn.name);
            let layout = packet.layout(&others, is_shown).with_context(own)?;
            body += &layout.lean().with_context(own)?;
            if counted.contains(packet.called) {
                body += &layout.size()?;
            }
            (packet.called.to_string(), layout.shape()?)
        } else {
            let is_here = |name: &str| packets.iter().any(|packet| packet.called == name);
            let next = frames.iter().position(|own| own.is_ready(&shapes, is_here));
            let names = || waiting.iter().map(|packet| packet.called).collect::<Vec<_>>().join(", ");
            let next = next.with_context(|| format!("structures use each other: {}", names()))?;
            let own = frames.remove(next);
            let (lean, shape) = own.lean(&shapes)?;
            body += &lean;
            (own.name().to_string(), shape)
        };
        if let Some(other) = others.get_mut(&name) {
            other.shape = shape;
        }
        shapes.insert(name, shape);
    }
    Ok(body)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What Lean has of the structures of a section 1, with these sentences and the numbers in them. The drawings are left out.
    fn written(space: &str, drawn: &str, sentences: &str, numbers: &[&str]) -> Result<String> {
        let text = "rfc9000";
        let indented: String = drawn.lines().map(|line| format!("   {line}\n")).collect();
        let mut reading = Reading::new(&format!("\n1.  A\n\n{indented}"));
        let structures = reading.structures()?;
        let sentences = sentences::read(sentences)?;
        let mut numbers = numbers.iter().map(|number| vec![(*number).to_string()]);
        let values: Vec<Vec<String>> = sentences
            .iter()
            .map(|own| if own.words.contains("{n}") { numbers.next().unwrap() } else { Vec::new() })
            .collect();
        let filled: Filled = sentences.iter().zip(values.iter().map(Vec::as_slice)).collect();
        let all = structures.iter().flat_map(|(section, all)| all.iter().map(move |own| (section, own)));
        let of_text: Vec<&Structure> = structures.iter().flat_map(|(_, all)| all).collect();
        let packets: Vec<Packet> = all
            .map(|(section, own)| Packet::new((text, section, own), &own.name, &filled, (&of_text, &[])))
            .collect::<Result<_>>()?;
        body(space, &packets, &[], false)
    }

    /// spec 069 FR1: a field can be that of another structure, and is as long as it is there (RFC 9000, 18.2).
    #[test]
    fn a_field_can_be_that_of_another_structure() {
        let drawn = "A {\n  Length (8),\n  ID (..),\n}\n\nB {\n  Size (8),\n  ID (8..160),\n}\n";
        let sentences = "rfc9000 1\n  Length: bytes of ID\n    The length of ID.\n  Size: bytes of ID\n    The size of ID.\n";
        let (_, own) = drawn.split_once("\n\n").unwrap();
        let lean =
            |drawn: &str, more: &str| written("Other", drawn, &format!("{sentences}{more}"), &[]).unwrap();
        let limit = "(fun bytes => 1 ≤ bytes.size ∧ bytes.size ≤ 20)";
        let count = |lean: &str| lean.matches(limit).count();
        assert_eq!((count(&lean(own, "")), count(&lean(drawn, ""))), (1, 1));
        assert_eq!(count(&lean(drawn, "  ID: as in B\n    As in B.\n")), 2);
    }

    /// spec 069 FR1: what a packet says of its own is in Lean, and what is always the same or follows from the rest is not: a constant, the
    /// flag of an optional field, and the length of another one. A number of variable length is there, with a default.
    #[test]
    fn a_packet_is_what_it_says() {
        let drawn = "Own Packet {\n  Form (1) = 1,\n  Extra Flag (1),\n  Rest (6),\n  Name Length (8),\n  Name (0..160),\n  [Extra (16)],\n  \
                     Data Length (i),\n  Data (..),\n}\n";
        let sentences = "rfc9000 1\n  Name Length: bytes of Name\n    The length of Name.\n  Extra: with Extra Flag\n    If the flag is set.\n  \
                         Data Length: bytes of Data\n    The length of Data.\n";
        let lean = written("Other", drawn, sentences, &[]).unwrap();
        let expected = "
/-- Own Packet (see RFC 9000, 1). Name Length: \"The length of Name.\" -/
structure OwnPacket where
  rest : Nat
  name : Bytes
  /-- \"If the flag is set.\" -/
  extra : Option Nat := none
  data : Bytes
  /-- \"The length of Data.\" -/
  data_length : VarInt := .of data.size
deriving DecidableEq, Repr

/-- How OwnPacket is written. -/
def OwnPacket.codec : Codec OwnPacket :=
  (((((Bits.flag.constant true).called \"Form\").and ((Bits.flag.called \"Extra Flag\").and ((Bits.number 6).called \"Rest\"))).on (Codec.number 1)).and fun ((), extra_flag, rest) =>
  ((Codec.number 1).called \"Name Length\").and fun name_length =>
  (((Codec.bytes name_length).only (·.size ≤ 20) .length).called \"Name\").and fun name =>
  (((Codec.number 2).when extra_flag).called \"Extra\").and fun extra =>
  (VarInt.codec.called \"Data Length\").and fun data_length =>
  ((Codec.bytes data_length.value).called \"Data\")).without
";
        assert_eq!(lean.lines().take(20).collect::<Vec<_>>(), expected.lines().collect::<Vec<_>>());
        for more in [
            "    (fun (((), extra_flag, rest), name_length, name, extra, data_length, data) => { rest, name, extra, data_length, data })\n",
            "    (fun x => (((), x.extra.isSome, x.rest), x.name.size, x.name, x.extra, x.data_length, x.data))\n",
            " => (extra_flag, name_length))\n",
        ] {
            assert!(lean.contains(more), "{more}: {lean}");
        }
    }

    /// spec 069 FR1: what is behind a length is as long as that says, a field without a length goes to the end, and one that is there more than once
    /// is a list.
    #[test]
    fn lengths_say_where_a_field_ends() {
        let sentences = "rfc9000 1\n  Length: bytes behind Length\n    Of the rest.\n";
        let sized = written("Other", "A {\n  Length (8),\n  B (8),\n  C (..),\n}\n", sentences, &[]).unwrap();
        for own in [
            "  ((\n    ((Codec.number 1).called \"B\").andAll fun b =>\n    (Whole.rest.called \"C\")).sized length)).without\n",
            "    (fun x => (1 + x.c.size, x.b, x.c))\n",
            "def A.codec : Codec A :=\n",
        ] {
            assert!(sized.contains(own), "{own}: {sized}");
        }
        let many = written("Other", "A {\n  B (8),\n  D (16) ...,\n}\n", "", &[]).unwrap();
        assert!(many.contains("def A.codec : Whole A :=\n") && many.contains("  d : List Nat\n"), "{many}");
        assert!(many.contains("(Whole.many (Codec.number 2))"), "{many}");
        let counted = "rfc9000 1\n  N: times D\n    How often D is there.\n";
        let counted = written("Other", "A {\n  N (i),\n  D (16) ...,\n}\n", counted, &[]).unwrap();
        assert!(
            counted.contains("  n : VarInt := .of d.length\n") && counted.contains(".times n.value"),
            "{counted}"
        );
        // The first bits of a field without a length fill up a byte.
        let bits = written("Other", "A {\n  Fixed (2) = 1,\n  Random (38..),\n}\n", "", &[]).unwrap();
        assert!(bits.contains("  random : Nat\n  random_rest : Bytes\n"), "{bits}");
        assert!(bits.contains("(Whole.rest.only (4 ≤ ·.size) .length)"), "{bits}");
    }

    /// spec 069 FR1: frames are one type, which their numbers tell apart, and one that goes to the end can only be the last.
    #[test]
    fn frames_are_one_type() {
        let drawn = "ONE Frame {\n  Type (i) = 0x01,\n}\n\nTWO Frame {\n  Type (i) = 0x02..0x03,\n  [Length (i)],\n  Data (..),\n}\n\nPacket Payload \
                     {\n  Frame (8..) ...,\n}\n";
        let sentences = "rfc9000 1\n  Type: shortest\n    The shortest.\n  Length: with type {n}\n    In type {n}.\n  Length: bytes of \
                         Data\n    The length of Data.\n  Data: to the end\n    To the end.\n";
        let lean = written("Quic", drawn, sentences, &["0x03"]).unwrap();
        for own in [
            "inductive Frame where\n  | one (frame : OneFrame)\n  | two (frame : TwoFrame)\n",
            "  if type = 0x01 then some 0x01\n  else if 0x02 ≤ type ∧ type ≤ 0x03 then some 0x02\n  else none\n",
            "    | some 0x01 => (OneFrame.codec.part.called \"ONE Frame\").map .one (fun | .one frame => some frame | _ => none)\n",
            "    | some 0x02 => (TwoFrame.codec.called \"TWO Frame\").map .two (fun | .two frame => some frame | _ => none)\n",
            "    | _ => .never .variant\n",
            "def TwoFrame.codec : Part TwoFrame :=\n",
            "((Part.upTo (length.map (·.value))).called \"Data\")",
            "bif x.length.isSome then 0x03 else 0x02",
            "(Part.many Frame.codec)",
        ] {
            assert!(lean.contains(own), "{own}: {lean}");
        }
        let twice = "ONE Frame {\n  Type (i) = 0x01,\n}\n\nTWO Frame {\n  Type (i) = 0x01,\n}\n";
        let shortest = "rfc9000 1\n  Type: shortest\n    The shortest.\n";
        assert!(
            format!("{:#}", written("Quic", twice, shortest, &[]).unwrap_err())
                .contains("two frames have the same type")
        );
    }

    /// spec 069 FR1: a structure that says too little, or that contradicts what a sentence says of it, is refused.
    #[test]
    fn what_nobody_can_read_is_refused() {
        for (drawn, sentences, why) in [
            ("A {\n  B (3),\n}\n", "", "it ends inside of a byte"),
            ("A {\n  B (3),\n  C (8..16),\n}\n", "", "nobody says its least"),
            ("A {\n  B (3),\n  C (i),\n}\n", "", "begins inside of a byte"),
            ("A {\n  B (..),\n  C (..),\n}\n", "", "nobody says where a field ends"),
            ("A {\n  B (9..),\n}\n", "", "9 bits are no bytes"),
            ("A {\n  [B (8)],\n}\n", "", "nobody says when B is there"),
            (
                "A {\n  L (8),\n  B (0..4000),\n}\n",
                "rfc9000 1\n  L: bytes of B\n    Of B.\n",
                "B can have a length that nobody can say",
            ),
            (
                "A {\n  L (8) = 3,\n  B (16),\n}\n",
                "rfc9000 1\n  L: bytes behind L\n    Of B.\n",
                "it has 2 bytes, and says 3",
            ),
            ("A {\n  L (8),\n}\n", "rfc9000 1\n  L: bytes of B\n    Of B.\n", "it has no B"),
            ("A {\n  B (..),\n}\n\nB {\n  A (..),\n}\n", "", "structures use each other"),
            (
                "A {\n  B (8),\n}\n\nC {\n  B (16),\n}\n",
                "rfc9000 1\n  B: as in C\n    As there.\n",
                "B is another field in C",
            ),
            ("A {\n  B (8),\n}\n", "rfc9000 1\n  B: as in C\n    As there.\n", "there is no C"),
        ] {
            let found = format!(
                "{:#}",
                written("Other", drawn, sentences, &[])
                    .err()
                    .map_or_else(String::new, |why| format!("{why:#}"))
            );
            assert!(found.contains(why), "{drawn}: `{found}`");
        }
    }

    /// What two texts say, each of a section 1, as what is made of them. The other texts say nothing.
    fn together(texts: &[(&str, &str)]) -> Result<BTreeMap<&'static str, Vec<(String, String)>>> {
        let all: Vec<Said> = SOURCES
            .iter()
            .map(|(name, _)| {
                let own = texts.iter().filter(|(text, _)| text == name).flat_map(|(_, own)| own.lines());
                let lines: String = own.map(|line| format!("   {line}\n")).collect();
                let text = format!("\n1.  A\n\n{lines}");
                Ok(Said {
                    structures: Reading::new(&text).structures()?,
                    values: Vec::new(),
                    items: Vec::new(),
                })
            })
            .collect::<Result<_>>()?;
        let found = packets(&all, &[], &[])?;
        let of = |packet: &Packet| (packet.called.to_string(), packet.place().to_string());
        Ok(found.iter().map(|(space, all)| (*space, all.iter().map(of).collect())).collect())
    }

    /// spec 069 FR1: a structure that several texts draw stands once and names them all, and one that another namespace has stands there. When
    /// the two are not the same, they are refused.
    #[test]
    fn what_several_texts_draw_stands_once() {
        let one = "Own Capsule {\n  Type (i) = 0x05,\n}\n";
        let datagram = |name: &str| format!("\n{name} Capsule {{\n  Type (i) = 0x00,\n}}\n");
        let own = format!("{one}{}", datagram("DATAGRAM"));
        let texts = |last: &str| {
            together(&[("rfc9297", &datagram("Datagram")), ("webtrans-http3", one), ("webtrans-http2", last)])
        };
        let found = texts(&own).unwrap();
        assert_eq!(
            found["WebTransport"],
            [(
                "Own Capsule".to_string(),
                "see draft-ietf-webtrans-http3, 1; see draft-ietf-webtrans-http2, 1".to_string()
            )]
        );
        assert_eq!(
            found["Http"],
            [(
                "Datagram Capsule".to_string(),
                "see RFC 9297, 1; see draft-ietf-webtrans-http2, 1".to_string()
            )]
        );
        for (from, to) in [("0x05", "0x06"), ("0x00", "0x01")] {
            let why = format!("{:#}", texts(&own.replace(from, to)).unwrap_err());
            assert!(why.contains("is another one in"), "{why}");
        }
    }

    /// spec 069 FR1: a value can be a name whose number a sentence says, and without that sentence nobody can write it.
    #[test]
    fn names_have_their_numbers_from_sentences() {
        let drawn = "A {\n  Type (i) = WT_A,\n  B (8),\n}\n";
        let sentence = "rfc9000 1\n  Type: WT_A is {n}\n    Its type is WT_A ({n}).\n";
        let why = format!("{:#}", written("Other", drawn, "", &[]).unwrap_err());
        assert!(why.contains("nobody says what WT_A is"), "{why}");
        // What reads the text puts the number there.
        let mut reading = Reading::new(&format!("\n1.  A\n\n{}", drawn.replace('\n', "\n   ")));
        let read = reading.structures().unwrap();
        assert_eq!(read[0].1[0].fields[0].value.as_ref().unwrap().name.as_deref(), Some("WT_A"));
        assert!(written("Other", drawn, sentence, &["0x07"]).unwrap().contains("Its type is WT_A (0x07)."));
    }

    /// spec 069 FR1, FR15: capsules are one type as frames are, and one that nobody knows is that of RFC 9297.
    #[test]
    fn capsules_are_one_type() {
        let drawn = "ONE Capsule {\n  Type (i) = 0x01,\n}\n\nTWO Capsule {\n  Type (i) = 0x02..0x03,\n}\n";
        let lean = written("WebTransport", drawn, "", &[]).unwrap();
        for own in [
            "inductive Capsule where\n  | one (capsule : ONECapsule)\n".replace("ONEC", "OneC"),
            "  | unknown (capsule : Http.Capsule)\n".to_string(),
            "    | _ => (Http.Capsule.codec.called \"Capsule\").map .unknown (fun | .unknown capsule => some capsule | _ => none)\n"
                .to_string(),
        ] {
            assert!(lean.contains(&own), "{own}: {lean}");
        }
    }

    /// spec 069 FR1: a length can count itself and what is before it, as those of SCTP do (RFC 9260, 3.2), and a drawing that says how much it is has to
    /// be right.
    #[test]
    fn lengths_can_count_everything() {
        let drawn = "A {\n  Type (8) = 1,\n  Length (16),\n  B (8),\n  C (..),\n}\n";
        let sentence = "rfc9000 1\n  Length: bytes of all\n    Of all.\n";
        let lean = written("Other", drawn, sentence, &[]).unwrap();
        assert!(lean.contains("(Whole.rest.called \"C\")).counting \"Length\" 2 3)"), "{lean}");
        assert!(!lean.contains("length : Nat"), "{lean}");
        let fixed = |bytes: u64| {
            drawn.replace("Length (16)", &format!("Length (16) = {bytes}")).replace("C (..)", "C (8)")
        };
        assert!(
            written("Other", &fixed(5), sentence, &[]).unwrap().contains("(Codec.number 2).constant 0x05")
        );
        for (drawn, why) in [
            (fixed(6), "it has 5 bytes, and says 6"),
            (drawn.replace("Length (16)", "Length (4),\n  D (4)"), "Length is a part of a byte"),
            (drawn.replace("Type (8) = 1", "D (..)"), "what is before Length has no length"),
        ] {
            let found = written("Other", &drawn, sentence, &[])
                .err()
                .map_or_else(String::new, |own| format!("{own:#}"));
            assert!(found.contains(why), "{drawn}: `{found}`");
        }
    }

    /// spec 069 FR1: a field can be other structures by a sentence, with bytes behind them up to a multiple of a number that can be missing at the
    /// end, and one that is there when there is more.
    #[test]
    fn structures_can_have_padding() {
        let drawn = "A {\n  Items (8),\n}\n\nB {\n  C (8),\n}\n";
        for (says, of, codec) in [
            ("several B, padded to {n} bytes", "List (Padded B)", "(Part.many (B.codec.padded 4 false))"),
            (
                "several B, padded to {n} bytes but for the last",
                "List (Padded B)",
                "(Part.many (B.codec.padded 4 true))",
            ),
            ("one B, padded to {n} bytes but for the last", "Padded B", "(B.codec.padded 4 true)"),
            ("several B", "List B", "(Whole.many B.codec)"),
            ("one B", "B", "(B.codec.called"),
        ] {
            let lean =
                written("Other", drawn, &format!("rfc9000 1\n  Items: {says}\n    Up to {{n}}.\n"), &["4"])
                    .unwrap();
            assert!(lean.contains(&format!("  items : {of}\n")) && lean.contains(codec), "{says}: {lean}");
        }
        let more = "A {\n  D (8),\n  [B (8)],\n}\n\nB {\n  C (8),\n}\n";
        let lean = written("Other", more, "rfc9000 1\n  B: if there is more\n    Or not.\n", &[]).unwrap();
        assert!(
            lean.contains("  b : Option B := none\n") && lean.contains("(B.codec.orNothing.called \"B\")"),
            "{lean}"
        );
    }

    /// spec 069 FR1: a sentence says how many bits a field has where a drawing shows others, and what its value is where it shows none.
    #[test]
    fn sentences_correct_a_drawing() {
        let drawn = "A {\n  B (9),\n  C (7),\n}\n";
        let sentences = "rfc9000 1\n  B: {n} bits\n    B: {n} bits.\n  C: {n} bits\n    C: {n} bits.\n  C: is {n}\n    It is {n}.\n";
        let lean = written("Other", drawn, sentences, &["8", "8", "0x03"]).unwrap();
        assert!(lean.contains("((Codec.number 1).called \"B\")"), "{lean}");
        assert!(lean.contains("(((Codec.number 1).constant 0x03).called \"C\")"), "{lean}");
        let twice = drawn.replace("C (7)", "C (7) = 1");
        let found = format!("{:#}", written("Other", &twice, sentences, &["8", "8", "0x03"]).unwrap_err());
        assert!(found.contains("C has a value already"), "{found}");
    }

    /// spec 069 FR1, FR16: a structure with the name of a kind says its type, or stops: nobody would find it among the others.
    #[test]
    fn every_frame_says_its_type() {
        let drawn =
            "ONE Message {\n  Message Type (8) = 1,\n}\n\nOTHER Message {\n  Message Typ (8) = 2,\n}\n";
        let found = format!("{:#}", written("Dcep", drawn, "", &[]).unwrap_err());
        assert!(found.contains("OTHER Message does not say its Message Type"), "{found}");
        assert!(
            written("Dcep", &drawn.replace("Typ (", "Type ("), "", &[]).unwrap().contains("| other (message")
        );
    }

    /// spec 069 FR1: names of the texts are those of types in Lean.
    #[test]
    fn names_of_packets_are_types() {
        for (own, expected) in [
            ("NEW_CONNECTION_ID Frame", "NewConnectionIdFrame"),
            ("1-RTT Packet", "OneRttPacket"),
            ("Retry Pseudo-Packet", "RetryPseudoPacket"),
            ("ACK Range", "AckRange"),
        ] {
            assert_eq!(camel(own), expected);
        }
        assert_eq!(placed("Http3", "HTTP/2 PRIORITY_UPDATE Frame"), ("Http2", "PRIORITY_UPDATE Frame"));
        assert_eq!(placed("Http3", "DATA Frame"), ("Http3", "DATA Frame"));
    }
}
