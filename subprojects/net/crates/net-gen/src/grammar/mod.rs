//! The grammars of the texts, whose rules are in ABNF (spec 069 FR2, FR5 to FR7, FR14, FR16, FR18): what a name stands for, in its own text or in
//! another one, and the same rule where a text prints it twice.

mod norm;
mod space;
mod write;

use std::borrow::Borrow;
use std::collections::{BTreeMap, HashMap};

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::abnf::{Choice, Count, Element, Part, Rule, Sequence, Sign};
use rfc_text::reading::Reading;

use self::norm::Set;
use self::space::Spaces;
use crate::examples::{self, Texts};
use crate::lean::Files;
use crate::whole;

/// A text with rules, and where they go.
pub struct Source {
    pub text: &'static str,
    /// The namespace behind `Net.Grammar`, which is the name of the module too.
    pub space: &'static str,
    pub about: &'static str,
    /// The texts whose rules it uses by their names without saying where they are, before those that every text can use.
    uses: &'static [&'static str],
    /// The sections with rules in the form of RFC 2616, which leave out the white space between words: the "implied *LWS rule".
    implied_space: &'static str,
    /// The text whose rules it changes: they are written as one.
    joins: Option<&'static str>,
    /// The sections with its rules, where it has others that only show something: `4 B.1`.
    sections: &'static str,
    /// Whether its lines may stand above its rules. Those of a text whose words may not be here (`xtask/words.toml`) have its name and the section alone.
    has_words: bool,
}

const fn source(
    text: &'static str,
    space: &'static str,
    about: &'static str,
    uses: &'static [&'static str],
) -> Source {
    Source { text, space, about, uses, implied_space: "", joins: None, sections: "", has_words: true }
}

const fn with_implied_space(source: Source, sections: &'static str) -> Source {
    Source { implied_space: sections, ..source }
}

const fn within(source: Source, sections: &'static str) -> Source {
    Source { sections, ..source }
}

const fn without_words(source: Source) -> Source {
    Source { has_words: false, ..source }
}

/// Sections in one string, each by itself.
fn named(sections: &'static str) -> Vec<&'static str> {
    sections.split(' ').filter(|section| !section.is_empty()).collect()
}

/// The rules that every text can use: "Certain basic rules are in uppercase" (RFC 5234, B.1).
const CORE: &str = "rfc5234";

pub const SOURCES: [Source; 49] = [
    within(
        source(
            CORE,
            "Core",
            "The rules that every grammar in ABNF can use (RFC 5234, B.1), and the grammar of ABNF itself (RFC 5234, 4; RFC 7405, 2.2).",
            &[],
        ),
        "4 B.1",
    ),
    // "Replace the <char-val> rule in Section 4 of [RFC5234] with the contents of Section 2.2" (RFC 7405, 2).
    Source { joins: Some(CORE), ..within(source("rfc7405", "Core", "", &[]), "2.2") },
    source("rfc3986", "Uri", "Addresses (RFC 3986).", &[]),
    // The file of the registry has a grammar too (RFC 5646, 3.1.1), which no browser reads.
    within(source("rfc5646", "Language", "Tags of languages (RFC 5646).", &[]), "2.1 2.2.9"),
    source("rfc4647", "LanguageRange", "Ranges of languages (RFC 4647).", &[]),
    source("rfc2978", "Charset", "Names of encodings (RFC 2978).", &[]),
    // What other texts take from it: addresses, and what these are made of. The rest is about messages of mail.
    within(
        source("rfc5322", "Mail", "The addresses of mail (RFC 5322).", &[]),
        "3.2.1 3.2.2 3.2.3 3.2.4 3.2.5 3.4 3.4.1 4.1 4.2 4.4",
    ),
    source("rfc9110", "Http", "The fields of HTTP (RFC 9110).", &[]),
    source("rfc9111", "HttpCaching", "The fields of HTTP's caches (RFC 9111).", &[]),
    // The field that these are parts of has no white space there any more (RFC 9111, 5.2).
    source("rfc5861", "HttpStale", "What a cache may do with stale responses (RFC 5861).", &["rfc9111"]),
    source("rfc9112", "Http1", "The messages of HTTP/1.1 (RFC 9112).", &[]),
    // Section 5.2 has one of frames too, whose values are numbers of bits: "a field with a length of 1 bit that takes values %x0 / %x1".
    within(
        with_implied_space(
            source(
                "rfc6455",
                "WebSocket",
                "The addresses and the fields of WebSocket (RFC 6455).",
                &["rfc9110"],
            ),
            "4.3 9.1",
        ),
        "3 4.2.2 4.3 9.1",
    ),
    source(
        "rfc7692",
        "WebSocketCompression",
        "What compression adds to the fields of WebSocket (RFC 7692).",
        &[],
    ),
    source("rfc7838", "AltSvc", "Alternative services (RFC 7838).", &[]),
    source("rfc8470", "EarlyData", "Early data in HTTP (RFC 8470).", &[]),
    source("rfc6750", "Bearer", "Bearer tokens (RFC 6750).", &[]),
    with_implied_space(
        source(
            "rfc4559",
            "Negotiate",
            "The authentication that is called Negotiate (RFC 4559).",
            &["rfc9110"],
        ),
        "4.1 4.2",
    ),
    source("rfc9651", "StructuredFields", "Structured fields (RFC 9651).", &["rfc9110"]),
    within(
        source(
            "rfc9421",
            "MessageSignatures",
            "What a signature of a message is computed over (RFC 9421).",
            &["rfc9651", "rfc9110"],
        ),
        "2.5",
    ),
    within(
        source("rfc8187", "ExtendedValue", "Values of parameters in other character sets (RFC 8187).", &[]),
        "3.2.1",
    ),
    within(
        with_implied_space(
            source(
                "rfc6266",
                "ContentDisposition",
                "The field `Content-Disposition` (RFC 6266).",
                &["rfc9110"],
            ),
            "4.1",
        ),
        "4.1",
    ),
    within(source("rfc8288", "Link", "The field `Link` (RFC 8288).", &["rfc9110", "rfc3986"]), "1.1 3 3.3"),
    source("rfc9460", "Svcb", "Service bindings as a zone file writes them (RFC 9460).", &[]),
    source("rfc1035", "Domain", "The names of domains that every program takes (RFC 1035).", &[]),
    source("rfc8866", "Sdp", "Descriptions of sessions (RFC 8866).", &["rfc5646", "rfc2978"]),
    source(
        "rfc8839",
        "SdpIce",
        "The attributes of ICE in descriptions of sessions (RFC 8839).",
        &["rfc8866"],
    ),
    source("rfc6544", "SdpIceTcp", "What ICE over TCP adds to them (RFC 6544).", &["rfc8839", "rfc8866"]),
    source(
        "rfc8122",
        "SdpFingerprint",
        "The fingerprint of a certificate in descriptions of sessions (RFC 8122).",
        &["rfc8866"],
    ),
    source("rfc8841", "SdpSctp", "SCTP in descriptions of sessions (RFC 8841).", &[]),
    source("rfc8842", "SdpDtls", "DTLS in descriptions of sessions (RFC 8842).", &[]),
    source("rfc4145", "SdpSetup", "Who connects, in descriptions of sessions (RFC 4145).", &["rfc8866"]),
    source("rfc3605", "SdpRtcp", "The port of RTCP in descriptions of sessions (RFC 3605).", &["rfc8866"]),
    source("rfc5888", "SdpGroup", "Groups of media in descriptions of sessions (RFC 5888).", &["rfc8866"]),
    source(
        "rfc8830",
        "SdpMsid",
        "The streams of media in descriptions of sessions (RFC 8830).",
        &["rfc8866"],
    ),
    source(
        "rfc4585",
        "SdpFeedback",
        "The feedback of RTCP in descriptions of sessions (RFC 4585).",
        &["rfc8866"],
    ),
    source(
        "rfc5104",
        "SdpCodecControl",
        "The messages that control a codec, in descriptions of sessions (RFC 5104).",
        &["rfc4585", "rfc8866"],
    ),
    source(
        "rfc8285",
        "SdpExtensions",
        "The extensions of RTP's header in descriptions of sessions (RFC 8285).",
        &["rfc8866"],
    ),
    source(
        "rfc6236",
        "SdpImage",
        "The sizes of images in descriptions of sessions (RFC 6236).",
        &["rfc8866"],
    ),
    source(
        "rfc6904",
        "SdpEncryptedExtensions",
        "Extensions of RTP's header that are encrypted (RFC 6904).",
        &["rfc8285", "rfc8866"],
    ),
    // Whose attribute says which extended reports of RTCP one wants.
    within(
        source(
            "rfc3611",
            "SdpExtendedReports",
            "The extended reports of RTCP in descriptions of sessions (RFC 3611).",
            &["rfc8866"],
        ),
        "5.1",
    ),
    source(
        "rfc5576",
        "SdpSource",
        "The attributes of one source in descriptions of sessions (RFC 5576).",
        &["rfc8866"],
    ),
    source(
        "rfc8851",
        "SdpRid",
        "The restrictions of a stream of RTP in descriptions of sessions (RFC 8851).",
        &["rfc8866"],
    ),
    source(
        "rfc8853",
        "SdpSimulcast",
        "Several streams of one source in descriptions of sessions (RFC 8853).",
        &["rfc8851"],
    ),
    within(
        source(
            "rfc3890",
            "SdpBandwidth",
            "The bandwidth of a stream without what carries it, and its packets in a second (RFC 3890).",
            &["rfc8866"],
        ),
        "6.6",
    ),
    within(
        source(
            "rfc8827",
            "SdpIdentity",
            "Who somebody says to be, in descriptions of sessions (RFC 8827).",
            &["rfc8866"],
        ),
        "5",
    ),
    source("rfc7064", "StunUri", "The addresses of STUN servers (RFC 7064).", &["rfc3986"]),
    source("rfc7065", "TurnUri", "The addresses of TURN servers (RFC 7065).", &["rfc3986"]),
    // What a server sends is for who writes one, but a client sends back what is in it.
    without_words(within(
        source(
            "layered-cookies",
            "Cookie",
            "The fields of cookies, and the dates that they have (draft-ietf-httpbis-layered-cookies).",
            &["rfc9110", "rfc1035"],
        ),
        "4.1.1 4.2.1 5.3.1",
    )),
    within(
        source("rfc2392", "ContentId", "Addresses of the parts of a message (RFC 2392).", &["rfc5322"]),
        "2",
    ),
];

/// Paragraphs in which something looks like a rule and is none, or that nobody needs beside the rules: the text, why, and the section and the beginning of each.
type NoRules = (&'static str, &'static str, &'static [(&'static str, &'static str)]);

const NO_RULES: [NoRules; 14] = [
    (
        "rfc5234",
        "notes on how rules are laid out",
        &[("4", "1. This syntax requires"), ("4", "2. This syntax uses")],
    ),
    ("rfc3986", "steps, which RFC 3986, 5.2 has", &[("5.3", "result = \"\"")]),
    ("rfc3986", AN_EXAMPLE, &[("B", "scheme = $2")]),
    ("rfc5322", "the body of a message of mail", &[("4.1", "obs-body")]),
    ("rfc9110", AN_EXAMPLE, &[("5.6.1.2", "example-list =")]),
    (
        "rfc6750",
        AN_EXAMPLE,
        &[
            ("3", "scope=\"openid"),
            ("3", "HTTP/1.1 401 Unauthorized WWW-Authenticate: Bearer realm=\"example\","),
        ],
    ),
    (
        "rfc9460",
        AN_EXAMPLE,
        &[
            ("2.3", "svc4.example.net. 7200 IN SVCB"),
            ("D.2", "example.com. SVCB 1 foo.example.com. ("),
            ("D.2", "example.com. SVCB 1 example.com. ("),
        ],
    ),
    (
        "rfc8866",
        "the names of the parts of a line, whose rule section 9 has",
        &[
            ("5.2", "o="),
            ("5.3", "s="),
            ("5.4", "i="),
            ("5.5", "u="),
            ("5.6", "e="),
            ("5.7", "c="),
            ("5.8", "b="),
            ("5.9", "t="),
            ("5.10", "r="),
            ("5.11", "z="),
            ("5.12", "k="),
            ("5.13", "a="),
            ("5.14", "m="),
            ("5.14", "m="),
        ],
    ),
    (
        "rfc8866",
        "which lines there are, in words",
        &[("5", "Session description"), ("5", "Time description"), ("5", "Media description, if present")],
    ),
    ("rfc8841", "the names of the parts of a line, whose rule RFC 8866, 9 has", &[("4.1", "m=<media>")]),
    ("rfc4145", "what RFC 4566 has, once more", &[("3", "media-field ")]),
    ("rfc5104", "a formula", &[("3.5.4.2", "y = mx + b"), ("4.2.1.1", "MxTBR = mantissa")]),
    ("rfc6236", "a range with names in it", &[("3.1.1.1", "par=[ratio_min")]),
    ("rfc6904", "a formula", &[("3", "EncryptedHeader =")]),
];

/// Copies of a rule that differ from the rule, each with why the rule is the right one: the text, the section with the copy, and the copy.
const OTHER_COPIES: [(&str, &str, &str, &str); 1] =
    [("rfc9110", "A", "ranges-specifier = range-unit \"=\" range-set", "erratum 7306 only corrects §14.1.1")];

/// What a text leaves to words, or to a text that is not here, and the elements that are meant.
struct Meant {
    /// One text, or all of them.
    text: Option<&'static str>,
    what: What,
    is: &'static str,
    /// The text whose rules these elements name. It is another one: names have no case, so the `DIGIT` of a text can be what is defined with it.
    of: &'static str,
    why: Why,
}

enum What {
    /// A name that no rule defines.
    Name(&'static str),
    /// `<a kind of number>`
    Words(&'static str),
}

/// Why these are meant: a sentence of a section, or what we know.
enum Why {
    Says(&'static str, &'static str),
    Known(&'static str),
}

const MEANT: [Meant; 6] = [
    Meant {
        text: Some("rfc4559"),
        what: What::Name("gssapi-data"),
        // "The token68 syntax allows the 66 unreserved URI characters ([URI]), plus a few others, so that it can hold a base64" (RFC 9110, 11.2).
        is: "token68",
        of: "rfc9110",
        why: Why::Says("4.2", "This directive contains the base64 encoding of an InitialContextToken"),
    },
    Meant {
        text: Some("rfc3605"),
        what: What::Name("space"),
        is: "SP",
        of: CORE,
        why: Why::Known("a rule of RFC 2327, whose grammar it uses"),
    },
    Meant {
        text: Some("rfc8866"),
        what: What::Words("defined in [RFC2978]"),
        is: "mime-charset",
        of: "rfc2978",
        why: Why::Known(
            "\"charset names are defined by the \"mime-charset\" ABNF rule defined in Section 2.3 of [RFC2978]\" (RFC 9110, 8.3.2)",
        ),
    },
    Meant {
        text: Some("rfc6266"),
        what: What::Words("the characters in token, followed by \"*\""),
        is: "1*tchar \"*\"",
        of: "rfc9110",
        why: Why::Known("a token is `1*tchar`"),
    },
    Meant {
        text: None,
        what: What::Words(
            "any one of the 52 alphabetic characters A through Z in upper case and a through z in lower case",
        ),
        is: "ALPHA",
        of: CORE,
        why: Why::Known("the same letters"),
    },
    Meant {
        text: None,
        what: What::Words("any one of the ten digits 0 through 9"),
        is: "DIGIT",
        of: CORE,
        why: Why::Known("the same digits"),
    },
];

/// Puts what is meant into the elements of a rule.
fn put_what_is_meant(choice: &mut Choice, text: &str) -> Result<()> {
    for part in choice.all.iter_mut().flatten() {
        let own = MEANT.iter().filter(|own| own.text.is_none_or(|of| of == text)).find(|own| {
            match (&own.what, &part.element) {
                (What::Name(own), Element::Rule(name)) => own == name,
                (What::Words(own), Element::Said(words)) => *own == words.trim(),
                _ => false,
            }
        });
        if let Some(own) = own {
            let mut is = Choice::read(own.is)?;
            ensure!(own.of != text, "what `{}` is in {text} would be itself", own.is);
            for part in is.all.iter_mut().flatten() {
                if let Element::Rule(name) = &mut part.element {
                    *name = format!("{} {name}", own.of);
                }
            }
            part.element = match &mut is.all[..] {
                [one] if one.len() == 1 && one[0].count.is_none() => one.remove(0).element,
                _ => Element::Group(is),
            };
        } else if let Element::Group(own) | Element::Optional(own) = &mut part.element {
            put_what_is_meant(own, text)?;
        }
    }
    Ok(())
}

/// Rules of a replaced text that a text adds to, and that have another name in the new one.
const RENAMED: [(&str, &str, &str, &str); 2] = [
    ("rfc6904", "extmap", "rfc8285", "extmap-value"),
    // "value = token | quoted-string" of RFC 2616.
    ("rfc6266", "value", "rfc9110", "parameter-value"),
];

const AN_EXAMPLE: &str = "an example";

/// What stands for a section of a text that is not here, since another text replaced it: the text and its section, and those of the new one. A
/// text that is named without a section has none here.
const REPLACED: [(&str, &str); 12] = [
    ("rfc2616 2.2", "rfc9110 5.6.2"),
    ("rfc2616 2.2", "rfc9110 5.6.4"),
    ("rfc2616 3.6", "rfc9110 5.6.6"),
    ("rfc5987 3.2", "rfc8187 3.2.1"),
    ("rfc7230 3.2.3", "rfc9110 5.6.3"),
    ("rfc7230 3.2.6", "rfc9110 5.6.2"),
    ("rfc7230 3.2.6", "rfc9110 5.6.4"),
    ("rfc7230 2.7", "rfc9110 4.1"),
    ("rfc7234 1.2.1", "rfc9111 1.2.2"),
    ("rfc4566", "rfc8866"),
    // RFC 9114 has no section 5.6. draft-ietf-httpbis-layered-cookies means RFC 9110, and its list of references has the other one behind the label.
    ("rfc9114 5.6.2", "rfc9110 5.6.2"),
    ("rfc9114 5.6.7", "rfc9110 5.6.7"),
];

/// What a text says of its rules: where they stand, and what its labels are.
pub struct Said {
    rules: Vec<(String, Vec<Rule>)>,
    labels: BTreeMap<String, String>,
    /// What a list is for who writes it, and for who reads it, where a text says it.
    lists: Option<Lists>,
    /// What it shows as examples.
    examples: Texts,
}

/// `1#element`, `#element`, and `#element` for who reads it, each as elements that have `element` in them.
#[derive(Clone, PartialEq, Eq)]
pub struct Lists {
    pub some: Choice,
    pub any: Choice,
    pub read: Choice,
}

/// A rule where a text has it.
pub struct Own<'a> {
    pub text: &'static str,
    pub section: &'a str,
    pub rule: &'a Rule,
}

/// A rule with all that its text says of it, and what follows from that.
struct Node<'a> {
    place: Place,
    own: Vec<Own<'a>>,
    /// Its alternatives.
    whole: Vec<&'a Sequence>,
    /// The rule of another text that it adds to.
    base: Option<usize>,
    /// The rules that its elements name, each once.
    uses: Vec<usize>,
    /// The rule that it is only another name of.
    alias: Option<usize>,
    /// The set of bytes that it is one byte of, when it always is.
    set: Option<Set>,
    has_lists: bool,
    /// Bit `i` is set when rule `i` is in it, or in one that it uses, and so on.
    reach: Vec<u64>,
}

/// The rules of all texts.
pub struct World<'a> {
    nodes: Vec<Node<'a>>,
    /// Their numbers, by the text and the name in lower case, for "Rule names are case insensitive" (RFC 5234, 2.1).
    index: HashMap<Place, usize>,
    /// Those of each text in its order.
    order: BTreeMap<&'static str, Vec<usize>>,
    labels: BTreeMap<&'static str, &'a BTreeMap<String, String>>,
    pub lists: &'a Lists,
}

/// The rule that a name stands for: its text, and its name in lower case.
pub type Place = (&'static str, String);

pub fn read(source: &Source, text: &mut Reading) -> Result<Said> {
    for (_, why, all) in NO_RULES.iter().filter(|own| own.0 == source.text) {
        for (section, beginning) in *all {
            text.leave_paragraph(&format!("§{section}"), beginning, why)?;
        }
    }
    for own in MEANT.iter().filter(|own| own.text == Some(source.text)) {
        match own.why {
            Why::Says(section, sentence) => drop(text.says(&format!("§{section}"), sentence)?),
            Why::Known(why) => ensure!(!why.is_empty(), "`{}` is meant without a reason", own.is),
        }
    }
    let lists = if source.text == "rfc9110" { Some(Lists::read(text)?) } else { None };
    let examples = examples::texts(source.text, text)?;
    let mut rules = text.rules(&named(source.sections))?;
    let mut all = rules.iter_mut().flat_map(|(_, own)| own);
    all.try_for_each(|rule| put_what_is_meant(&mut rule.is, source.text))?;
    let all: Vec<Rule> = rules.iter().flat_map(|(_, own)| own).cloned().collect();
    for section in named(source.implied_space) {
        let own = rules.iter_mut().find(|(own, _)| own == section);
        let (_, own) = own.with_context(|| format!("§{section} has no rule"))?;
        for rule in own {
            rule.is = Spaces(&all).rule(rule).with_context(|| format!("§{section}, {}", rule.name))?;
        }
    }
    ensure!(!rules.is_empty(), "it has no rule");
    whole::check(source.text, text, rules.iter().map(|(section, _)| section))?;
    let labels = text.references();
    text.ask_for_no_more();
    Ok(Said { rules, labels, lists, examples })
}

impl Lists {
    fn read(text: &mut Reading) -> Result<Lists> {
        let mut one = |section: &str, beginning: &str| {
            let paragraph = text.example(section, beginning)?;
            let words = paragraph.lines.iter().map(|line| line.trim()).collect::<Vec<_>>().join(" ");
            Choice::read(words.strip_prefix(beginning).unwrap_or_default()).with_context(|| words.clone())
        };
        let some = one("§5.6.1.1", "1#element =>")?;
        let any = one("§5.6.1.1", "#element =>")?;
        let read = one("§5.6.1.2", "#element =>")?;
        ensure!(any.print() == "[ 1#element ]", "§5.6.1.1: `#element` is `{}`", any.print());
        Ok(Lists { some, any, read })
    }
}

/// What was read, in words.
pub fn count(all: &[Said]) -> String {
    let rules: usize = all.iter().flat_map(|said| &said.rules).map(|(_, own)| own.len()).sum();
    format!("ABNF: {rules} rules in {} texts", all.len())
}

/// `RFC 9110`, and a draft by its name without the version.
fn cited(text: &str) -> String {
    match text.strip_prefix("rfc") {
        Some(number) => format!("RFC {number}"),
        // The other groups of the IETF have nothing here.
        None => format!("draft-ietf-httpbis-{text}"),
    }
}

impl<'a> World<'a> {
    pub fn new<T: Borrow<Said>>(all: &'a [T]) -> Result<World<'a>> {
        let mut world = World {
            nodes: Vec::new(),
            index: HashMap::new(),
            order: BTreeMap::new(),
            labels: BTreeMap::new(),
            lists: all
                .iter()
                .find_map(|said| said.borrow().lists.as_ref())
                .context("nobody says what a list is")?,
        };
        let mut replaced = Vec::new();
        for (source, said) in SOURCES.iter().zip(all) {
            let said = said.borrow();
            let whose = source.joins.unwrap_or(source.text);
            world.labels.insert(source.text, &said.labels);
            for (section, rules) in &said.rules {
                for rule in rules {
                    let place = (whose, rule.name.to_lowercase());
                    let i = *world.index.entry(place.clone()).or_insert_with(|| {
                        world.order.entry(whose).or_default().push(world.nodes.len());
                        world.nodes.push(Node::of(place));
                        world.nodes.len() - 1
                    });
                    let own = &mut world.nodes[i].own;
                    // One that joins another text has its rules instead of those.
                    if own.first().is_some_and(|own| own.text != source.text) {
                        replaced.push((i, std::mem::take(own)));
                    }
                    own.push(Own { text: source.text, section, rule });
                }
            }
        }
        world.connect()?;
        // The strings of RFC 5234 are what RFC 7405 has between its quotes.
        ensure!(replaced.len() == 1, "RFC 7405 replaces {} rules", replaced.len());
        for (i, own) in &replaced {
            let place = &world.nodes[*i].place;
            let quoted = world.node(&(CORE, "quoted-string".to_string()))?.own[0].rule;
            let is_same = world.norm(place, &own[0].rule.is)? == world.norm(place, &quoted.is)?;
            ensure!(place.1 == "char-val" && is_same, "{} was `{}`", place.1, own[0].rule.print());
        }
        for node in &world.nodes {
            let name = || format!("{}, {}", node.place.0, node.own[0].rule.name);
            world.check(&node.place, &node.own).with_context(name)?;
        }
        Ok(world)
    }

    /// Find what each rule is made of, which others it names, and what follows from that.
    fn connect(&mut self) -> Result<()> {
        for i in 0..self.nodes.len() {
            let node = &self.nodes[i];
            let first = node.own.iter().map(|own| own.rule).find(|rule| rule.sign != Sign::Adds);
            let added = node.own.iter().map(|own| own.rule).filter(|rule| rule.sign == Sign::Adds);
            // "ruleset = alt1 / alt2" and "ruleset =/ alt3" are "ruleset = alt1 / alt2 / alt3" (RFC 5234, 3.3).
            let whole = first.into_iter().chain(added).flat_map(|rule| &rule.is.all).collect();
            let base = if first.is_none() { self.adds_to(&node.place) } else { None };
            let node = &mut self.nodes[i];
            (node.whole, node.base) = (whole, base);
        }
        for i in 0..self.nodes.len() {
            let node = &self.nodes[i];
            let mut uses: Vec<usize> = node.base.into_iter().collect();
            for element in node.whole.iter().flat_map(|own| elements(own)) {
                let used = match element {
                    Element::Rule(name) => self.resolve(&node.place, name)?,
                    Element::Said(words) => self.said(&node.place, words)?,
                    _ => continue,
                };
                let used = self.number(&used)?;
                if !uses.contains(&used) {
                    uses.push(used);
                }
            }
            let is_name = matches!(&node.whole[..], [own] if matches!(&own[..], [Part { count: None, element: Element::Said(_) }]));
            let alias = if is_name && node.base.is_none() { uses.first().copied() } else { None };
            let node = &mut self.nodes[i];
            (node.uses, node.alias) = (uses, alias);
        }
        self.gives_something()?;
        // What is reached grows until nothing new comes.
        let words = self.nodes.len().div_ceil(64);
        for node in &mut self.nodes {
            node.reach = vec![0; words];
            node.uses.iter().for_each(|used| node.reach[used / 64] |= 1 << (used % 64));
        }
        loop {
            let mut is_new = false;
            for i in (0..self.nodes.len()).rev() {
                let mut reach = std::mem::take(&mut self.nodes[i].reach);
                for used in &self.nodes[i].uses {
                    // One that has itself in it adds nothing to itself.
                    for (own, other) in reach.iter_mut().zip(&self.nodes[*used].reach) {
                        is_new |= *other & !*own != 0;
                        *own |= other;
                    }
                }
                self.nodes[i].reach = reach;
            }
            if !is_new {
                break;
            }
        }
        for i in 0..self.nodes.len() {
            let has_own = |i: usize| self.nodes[i].whole.iter().any(|own| has_list(own));
            let has_lists =
                has_own(i) || (0..self.nodes.len()).any(|other| self.has(i, other) && has_own(other));
            self.nodes[i].has_lists = has_lists;
        }
        // The sets of those that a rule names come before its own.
        let mut order: Vec<usize> = (0..self.nodes.len()).collect();
        order.sort_by_key(|i| self.nodes[*i].reach.iter().map(|word| word.count_ones()).sum::<u32>());
        for i in order {
            if !self.has(i, i) {
                self.nodes[i].set = self.set_of(i)?;
            }
        }
        Ok(())
    }

    /// Refuses a rule that gives no text at all, because each of its alternatives needs itself.
    fn gives_something(&self) -> Result<()> {
        fn part(world: &World, at: &Place, part: &Part, known: &[bool]) -> Result<bool> {
            let least = match part.count {
                Some(Count::Exactly(count)) => count,
                Some(Count::Times(least, _) | Count::List(least, _)) => least.unwrap_or(0),
                None => 1,
            };
            Ok(least == 0
                || match &part.element {
                    Element::Rule(name) => known[world.number(&world.resolve(at, name)?)?],
                    Element::Said(words) => known[world.number(&world.said(at, words)?)?],
                    Element::Group(own) => choice(world, at, own.all.iter(), known)?,
                    _ => true,
                })
        }
        fn choice<'b>(
            world: &World,
            at: &Place,
            mut all: impl Iterator<Item = &'b Sequence>,
            known: &[bool],
        ) -> Result<bool> {
            all.try_fold(false, |found, own| {
                let is_one = || {
                    own.iter().try_fold(true, |all, one| {
                        Ok::<_, anyhow::Error>(all && part(world, at, one, known)?)
                    })
                };
                Ok(found || is_one()?)
            })
        }
        let mut known = vec![false; self.nodes.len()];
        loop {
            let mut is_new = false;
            for (i, node) in self.nodes.iter().enumerate() {
                if !known[i] {
                    known[i] = node.base.is_some_and(|base| known[base])
                        || choice(self, &node.place, node.whole.iter().copied(), &known)?;
                    is_new |= known[i];
                }
            }
            if !is_new {
                break;
            }
        }
        let nothing = self.nodes.iter().zip(&known).find(|(_, is_known)| !**is_known);
        ensure!(
            nothing.is_none(),
            "{:?} gives nothing, since it needs itself",
            nothing.map(|(node, _)| &node.place)
        );
        Ok(())
    }

    fn has(&self, from: usize, to: usize) -> bool {
        self.nodes[from].reach[to / 64] >> (to % 64) & 1 == 1
    }

    fn number(&self, place: &Place) -> Result<usize> {
        self.index.get(place).copied().with_context(|| format!("{} has no rule {}", place.0, place.1))
    }

    fn node(&self, place: &Place) -> Result<&Node<'a>> {
        Ok(&self.nodes[self.number(place)?])
    }

    fn source(text: &str) -> Result<&'static Source> {
        SOURCES
            .iter()
            .find(|own| own.text == text)
            .with_context(|| format!("nobody reads the rules of {text}"))
    }

    /// Where a text prints a rule twice, both have to give the same. An appendix has them once more with the lists as who writes them has them.
    fn check(&self, place: &Place, all: &[Own]) -> Result<()> {
        let first = &all[0];
        let is_known = |own: &&Own| {
            let copy = own.rule.print();
            own.rule.sign == Sign::Adds
                || OTHER_COPIES
                    .iter()
                    .any(|other| (other.0, other.1, other.2) == (own.text, own.section, &copy))
        };
        for other in all[1..].iter().filter(|own| !is_known(own)) {
            let (one, two) = (self.norm(place, &first.rule.is)?, self.norm(place, &other.rule.is)?);
            ensure!(
                one == two,
                "§{} has `{}`, and §{} `{}`",
                first.section,
                first.rule.print(),
                other.section,
                other.rule.print()
            );
        }
        Ok(())
    }

    /// The rule of another text that one adds to, which its own text does not define.
    fn adds_to(&self, place: &Place) -> Option<usize> {
        let renamed = RENAMED.iter().find(|own| own.0 == place.0 && own.1 == place.1);
        let name = renamed.map_or(place.1.as_str(), |own| own.3);
        let uses = SOURCES.iter().find(|own| own.text == place.0)?.uses;
        uses.iter().find_map(|text| self.index.get(&(*text, name.to_string()))).copied()
    }

    /// The rules of a text in its order.
    fn of(&self, text: &'static str) -> &[usize] {
        self.order.get(text).map_or(&[], Vec::as_slice)
    }

    /// The rule that a name stands for in the rule at this place. One with the name of a text before it is that text's (`MEANT`).
    pub fn resolve(&self, at: &Place, name: &str) -> Result<Place> {
        if let Some((text, name)) = name.split_once(' ') {
            let place = (World::source(text)?.text, name.to_lowercase());
            ensure!(self.index.contains_key(&place), "{text} has no rule {name}");
            return Ok(place);
        }
        let name = name.to_lowercase();
        let own = (at.0, name.clone());
        if self.index.contains_key(&own) {
            return Ok(own);
        }
        let uses = World::source(at.0)?.uses.iter().chain([&CORE]);
        let place = uses.map(|text| (*text, name.clone())).find(|place| self.index.contains_key(place));
        place.with_context(|| format!("{}, {}: no rule is `{name}`", at.0, at.1))
    }

    /// The rule that these words are about: `host, see [URI], Section 3.2.2`, `SP definition from RFC 5234`, `Defined in RFC 4566`. `own` is the rule
    /// that is defined with them.
    pub fn said(&self, at: &Place, words: &str) -> Result<Place> {
        let words = words.trim();
        // "angle brackets may be used around a rule name whenever their presence facilitates in discerning the use of a rule name" (RFC 5234, 2.1)
        if words.chars().all(|c| c.is_ascii_alphanumeric() || c == '-') {
            return self.resolve(at, words);
        }
        let error = || format!("{}, {}: nobody knows what `{words}` is", at.0, at.1);
        let (name, label, section) = pointed(words).with_context(error)?;
        // The rule itself has the name where the words have none.
        let name = name.unwrap_or(at.1.as_str());
        let known = self.labels.get(at.0).and_then(|labels| labels.get(label));
        let text = known.cloned().unwrap_or_else(|| label.replace(' ', "").to_lowercase());
        let name = RENAMED.iter().find(|own| own.0 == at.0 && own.1 == name).map_or(name, |own| own.3);
        let old = section.map_or(text.clone(), |section| format!("{text} {section}"));
        let new = REPLACED.iter().filter(|own| own.0 == old).map(|own| own.1);
        let mut places: Vec<(&str, Option<&str>)> = new
            .map(|own| own.split_once(' ').map_or((own, None), |(text, section)| (text, Some(section))))
            .collect();
        if places.is_empty() {
            places.push((text.as_str(), section));
        }
        for (text, section) in places {
            let Some(source) = SOURCES.iter().find(|own| own.text == text) else { continue };
            let is_there = |own: &Own| section.is_none_or(|section| own.section == section);
            let place = (source.text, name.to_lowercase());
            if let Some(i) = self.index.get(&place) {
                if self.nodes[*i].own.iter().any(is_there) {
                    return Ok(place);
                }
                continue;
            }
            // The section can have it from another text: RFC 5104 takes `byte-string` from RFC 4585, 4.2, and that from RFC 4566.
            let all = self.order.get(text).into_iter().flatten().flat_map(|i| &self.nodes[*i].own);
            let is_used = all
                .filter(|own| is_there(own))
                .flat_map(|own| own.rule.is.elements())
                .any(|element| matches!(element, Element::Rule(own) if own.eq_ignore_ascii_case(name)));
            if is_used {
                return self.resolve(&(source.text, String::new()), name);
            }
        }
        bail!("{}: {text} has no such rule there", error())
    }
}

/// Where these words point: the name of a rule where they have one, the label of its text, and the section where they say it. All the ways in
/// which texts say it are here, and no other.
fn pointed(words: &str) -> Option<(Option<&str>, &str, Option<&str>)> {
    // `host, see [URI], Section 3.2.2`, `delta-seconds; see [RFC7234], Section 1.2.1`, `host, defined in [RFC3986], Section 3.2.2`
    for between in [", see [", "; see [", ", defined in ["] {
        if let Some((name, rest)) = words.split_once(between) {
            let (label, section) = rest.split_once("], Section ")?;
            return Some((Some(name), label, Some(section)));
        }
    }
    // `SP definition from RFC 5234`
    if let Some((name, label)) = words.split_once(" definition from ") {
        return Some((Some(name), label, None));
    }
    // `as defined in section 4.2 of [RFC4585]`, `as defined in [RFC4566]`, `as defined in RFC 4566`, `Defined in RFC 4566`
    if let Some(rest) = words.strip_prefix("as defined in section ") {
        let (section, label) = rest.split_once(" of [")?;
        return Some((None, label.strip_suffix(']')?, Some(section)));
    }
    if let Some(label) = words.strip_prefix("as defined in [") {
        return Some((None, label.strip_suffix(']')?, None));
    }
    let label = words.strip_prefix("as defined in ").or(words.strip_prefix("Defined in "));
    label.filter(|label| label.starts_with("RFC ")).map(|label| (None, label, None))
}

impl<'a> Node<'a> {
    fn of(place: Place) -> Node<'a> {
        let (own, whole, uses, reach) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        Node { place, own, whole, base: None, uses, alias: None, set: None, has_lists: false, reach }
    }
}

/// Whether one of these elements is a list, or has one in it.
fn has_list(sequence: &Sequence) -> bool {
    sequence.iter().any(|part| {
        matches!(part.count, Some(Count::List(..)))
            || matches!(&part.element, Element::Group(own) | Element::Optional(own) if own.all.iter().any(has_list))
    })
}

/// These elements, and those inside of them.
fn elements(sequence: &Sequence) -> Vec<&Element> {
    let mut found = Vec::new();
    for part in sequence {
        found.push(&part.element);
        if let Element::Group(own) | Element::Optional(own) = &part.element {
            found.extend(own.elements());
        }
    }
    found
}

/// The modules, each with its path. When `is_shown` is false, the comments do not show the lines of the texts.
pub fn files<T: Borrow<Said>>(all: &[T], is_shown: bool) -> Result<Files> {
    let mut files = write::files(&World::new(all)?, is_shown)?;
    if is_shown {
        let own = SOURCES.iter().zip(all).filter(|(source, _)| source.space == "Core");
        let mut rules = Vec::new();
        for (source, said) in own {
            for (section, own) in &said.borrow().rules {
                let place = format!("{}, {section}", cited(source.text));
                // Those with words of an erratum are the RFC Editor's.
                let own = own.iter().filter(|rule| rule.errata.is_empty());
                rules.extend(own.map(|rule| (place.clone(), rule.lines.clone())));
            }
        }
        files.push(examples::module_of_rules(&rules));
    }
    for (source, said) in SOURCES.iter().zip(all) {
        if !said.borrow().examples.is_empty() {
            files.push(examples::module_of_texts(source.text, &said.borrow().examples));
        }
    }
    Ok(files)
}

#[cfg(test)]
mod tests {
    use super::*;

    const LIST: &str = "element *( OWS \",\" OWS element )";

    /// What the texts say when these have these rules, each in its section 1 or in those that are named, and the others none. RFC 5234 and RFC 7405
    /// have what the others need.
    fn said(texts: &[(&str, &str)]) -> Vec<Said> {
        let own = |name: &str| {
            match name {
            CORE => "\n1.  A\n\n   char-val = %x22 %x61 %x22\n   ALPHA = %x41-5A / %x61-7A\n   DIGIT = %x30-39\n   SP = %x20\n".to_string(),
            "rfc7405" => "\n1.  A\n\n   char-val = quoted-string\n   quoted-string = %x22 %x61 %x22\n".to_string(),
            _ => {
                let all = texts.iter().filter(|(text, _)| *text == name);
                let rules = |(_, rules): &(&str, &str)| rules.lines().map(|line| format!("   {line}\n")).collect::<String>();
                all.enumerate().map(|(i, own)| format!("\n{}.  A\n\n{}", i + 1, rules(own))).collect()
            }
        }
        };
        let of = |source: &Source| {
            let choice = |text: &str| Choice::read(text).unwrap();
            let read = choice("[ element ] *( OWS \",\" OWS [ element ] )");
            let lists = Lists { some: choice(LIST), any: choice("[ 1#element ]"), read };
            let rules = Reading::new(&own(source.text)).rules(&[]).unwrap();
            Said { rules, labels: BTreeMap::new(), lists: Some(lists), examples: vec![] }
        };
        SOURCES.iter().map(of).collect()
    }

    const OWN: &str = "OWS = *SP\nRWS = 1*SP\ntoken = 1*ALPHA";

    /// The module of a text with these rules, beside those of RFC 9110, and why there is none.
    fn module(space: &str, texts: &[(&str, &str)]) -> Result<String> {
        let mut all = vec![("rfc9110", OWN)];
        all.extend(texts);
        let files = files(&said(&all), true)?;
        let path = format!("Grammar/{space}.lean");
        files.into_iter().find(|(own, _)| *own == path).map(|(_, lean)| lean).context("no module")
    }

    /// What stands for a rule in a module.
    fn defined<'a>(lean: &'a str, name: &str) -> &'a str {
        let (_, rest) = lean.split_once(&format!("def {name}")).unwrap();
        let (_, rest) = rest.split_once(":=\n  ").unwrap();
        rest.split_once("\n\n").unwrap().0
    }

    /// spec 069 FR2: a rule is a definition with the name of its text, one that is a byte is a set of bytes, and one that only names a rule of
    /// another text is that one, which has to be where the words say.
    #[test]
    fn names_stand_for_rules_of_other_texts() {
        let own = "token = <token, see [RFC9110], Section 1>\ntwo = token \"=\" SP\none-byte = DIGIT / \"a\"\nx = <two>";
        let lean = module("Http1", &[("rfc9112", own)]).unwrap();
        assert_eq!(defined(&lean, "token"), "Http.token");
        assert_eq!(defined(&lean, "two"), ".rule \"Http1.two\" (.inOrder [token, .text \"=\", Core.SP])");
        assert_eq!(defined(&lean, "one_byte"), ".oneOf [Core.DIGIT, .text \"a\"]");
        assert_eq!(defined(&lean, "x"), "two");
        assert!(
            lean.contains("import Net.Gen.Grammar.Http\n")
                && lean.contains("/-- `two = token \"=\" SP` (see RFC 9112, 1) -/")
        );
        // RFC 9110 has what RFC 7230 had in its section 3.2.6, and not in this one.
        for (rule, why) in [
            ("token = <token, see [RFC9110], Section 2>", "has no such rule there"),
            ("token = <token, see [RFC7230], Section 3.2.6>", "has no such rule there"),
            ("a = <a kind of number>", "nobody knows what `a kind of number` is"),
            ("a = nothing", "no rule is `nothing`"),
            ("a = %x100", "is no byte"),
        ] {
            let found = module("Http1", &[("rfc9112", rule)]).err().map(|why| format!("{why:#}"));
            assert!(found.as_ref().is_some_and(|own| own.contains(why)), "{rule}: {found:?}");
        }
        // A rule can add to the one of a text that it uses.
        let more = [("rfc8839", "kind = \"host\""), ("rfc6544", "kind =/ \"tcp\"")];
        assert_eq!(
            defined(&module("SdpIceTcp", &more).unwrap(), "kind"),
            ".rule \"SdpIceTcp.kind\" (.oneOf [SdpIce.kind, .text \"tcp\"])"
        );
    }

    /// spec 069 FR2, spec 003 FR14: the rules of a text whose words may not be here are there, each under the place of its text, and none of its
    /// lines; and `xtask/words.toml` has nobody else among the texts with rules.
    #[test]
    fn rules_can_be_cited_without_their_words() {
        let own = "pair = token BWS\n      ; a remark of the text\nBWS = OWS";
        let lean = module("Cookie", &[("layered-cookies", own)]).unwrap();
        assert_eq!(defined(&lean, "pair"), ".rule \"Cookie.pair\" (.inOrder [Http.token, BWS])");
        assert!(
            lean.contains("\n/-- (see draft-ietf-httpbis-layered-cookies, 1) -/\ndef pair")
                && !lean.contains("remark"),
            "{lean}"
        );
        let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../../xtask/words.toml");
        let said = std::fs::read_to_string(root).unwrap();
        for source in SOURCES {
            let is_refused = said.lines().any(|line| line.starts_with(&format!("{} = \"no: ", source.text)));
            assert_eq!(source.has_words, !is_refused, "{}", source.text);
        }
    }

    /// spec 069 FR2: a rule that has itself in it, or in one that it uses, says so by how many rules it is around.
    #[test]
    fn rules_can_stand_in_themselves() {
        let own = "comment = \"(\" *content \")\"\ncontent = ALPHA / comment\nboth = comment content";
        let lean = module("Mail", &[("rfc5322", own)]).unwrap();
        let inner = "(.rule \"Mail.content\" (.oneOf [Core.ALPHA, .again 1]))";
        let whole =
            format!(".rule \"Mail.comment\" (.inOrder [.text \"(\", .times 0 none {inner}, .text \")\"])");
        assert_eq!(defined(&lean, "comment"), whole);
        assert_eq!(defined(&lean, "both"), ".rule \"Mail.both\" (.inOrder [comment, content])");
    }

    /// spec 069 FR2: a rule that every way needs itself for gives nothing, and is refused. What is meant by words is the rule of another text, also
    /// where the rule itself has that name.
    #[test]
    fn rules_give_something() {
        let digits = "digit = <any one of the ten digits 0 through 9>\nlist = digit / digit list";
        let mut all = said(&[("rfc1035", digits)]);
        for (_, rules) in all.iter_mut().flat_map(|said| &mut said.rules) {
            rules.iter_mut().for_each(|rule| put_what_is_meant(&mut rule.is, "rfc1035").unwrap());
        }
        let files = files(&all, true).unwrap();
        let (_, lean) = files.iter().find(|(path, _)| path == "Grammar/Domain.lean").unwrap();
        assert_eq!(defined(lean, "digit"), "Core.DIGIT");
        for own in ["a = a", "a = \"x\" b\nb = 1*( a / \"y\" b )", "a = [ \"x\" ] a / 2a"] {
            let found = module("Http1", &[("rfc9112", own)]).err().map(|why| format!("{why:#}"));
            assert!(found.as_ref().is_some_and(|why| why.contains("gives nothing")), "{own}: {found:?}");
        }
        assert!(module("Http1", &[("rfc9112", "a = \"x\" [ a ]\nb = *b\nc = #c \"x\"")]).is_ok());
    }

    /// spec 069 FR2: a rule that stands in a text twice gives the same in both places, however it is written, or the text is refused.
    #[test]
    fn rules_that_differ_are_refused() {
        let first = "a = \"x\" \"y\"\nb = %x21 / DIGIT\nc = 1*( b )\nd = #b\ne = 1#b";
        let again = format!(
            "a = \"xy\"\nb = \"!\" / DIGIT\nc = 1*b\nd = [ {0} ]\ne = {0}",
            LIST.replace("element", "b")
        );
        let of = |again: &str| module("Http", &[("rfc9110", first), ("rfc9110", again)]);
        assert!(of(&again).unwrap().contains("(see RFC 9110, 2 and 3)"));
        for (from, to) in [
            ("\"xy\"", "\"xz\""),
            ("\"!\"", "\"-\""),
            ("c = 1*b", "c = *b"),
            ("e = b", "e = [ b ]"),
            ("/ DIGIT", "/ DIGIT / \"!\""),
        ] {
            let other = again.replace(from, to);
            let found = of(&other).err().map(|why| format!("{why:#}")).unwrap_or_default();
            assert!(other != again && found.contains("§2 has `"), "{to}: {found}");
        }
    }

    /// spec 069 FR2: a rule with a list is another one for who writes it and who reads it, and so is every rule that uses it (RFC 9110, 5.6.1).
    #[test]
    fn lists_are_for_who_writes_or_reads() {
        let own = "x = 1#token\ny = \"y\" x\nz = #( token \"=\" )";
        let lean = module("Http", &[("rfc9110", own)]).unwrap();
        assert!(lean.contains("def x (who : Side) : Abnf") && lean.contains("def y (who : Side) : Abnf"));
        assert_eq!(defined(&lean, "x"), ".rule \"Http.x\" (list who 1 token)");
        assert_eq!(defined(&lean, "y"), ".rule \"Http.y\" (.inOrder [.text \"y\", x who])");
        assert_eq!(defined(&lean, "z"), ".rule \"Http.z\" (list who 0 (.inOrder [token, .text \"=\"]))");
        let lean = module("WebSocket", &[("rfc6455", "z = 1#token")]).unwrap();
        assert_eq!(defined(&lean, "z"), ".rule \"WebSocket.z\" (Http.list who 1 Http.token)");
    }
}
