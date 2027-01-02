//! The published pages of the web standards (spec 020 FR1): Bikeshed's output for DOM, Fetch, Web IDL
//! and URL, Wattsi's for HTML, ReSpec's for Pointer Events.
//!
//! A page is read into a tree. An algorithm is found by the id of the `<dfn>` that names it: the
//! paragraph around it introduces it, and the list after that paragraph holds its steps. Where the
//! definition is in a heading, the list is the first one of its section, and the paragraph in front of it, if
//! there is one, introduces it. Each step
//! becomes one line of prose with the marks of `prose.rs`: `<var>event</var>’s <a>dispatch flag</a>`
//! is `_event_'s dispatch flag`. That change of markup is one fixed function (`Writer`), so comparing
//! lines compares the standard's words.

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::sync::OnceLock;

use anyhow::{Context, Result, bail, ensure};

use crate::cases;
use crate::forms::Forms;
use crate::prose::{Link, Text};

/// A part of a page.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Node {
    Text(Piece),
    Element(Element),
}

/// Some words of a page, and their number among all that it has. It counts from 1 on: words that were put there have 0.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Piece {
    pub words: String,
    pub number: usize,
}

impl std::ops::Deref for Piece {
    type Target = String;

    fn deref(&self) -> &String {
        &self.words
    }
}

impl From<String> for Piece {
    fn from(words: String) -> Piece {
        Piece { words, number: 0 }
    }
}

/// An element with its attributes and what is in it.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Element {
    pub name: String,
    pub attributes: Vec<(String, String)>,
    pub children: Vec<Node>,
}

impl Element {
    /// The value of an attribute; empty when it is not there.
    pub fn attribute(&self, name: &str) -> &str {
        self.attributes.iter().find(|(n, _)| n == name).map_or("", |(_, v)| v)
    }

    pub fn has_class(&self, class: &str) -> bool {
        self.attribute("class").split_whitespace().any(|c| c == class)
    }
}

/// The attribute of the root of a page with the file that it is from, for a text of several pages.
pub const PAGE: &str = "#file";

/// Elements that have no content and no end tag.
const VOID: &[&str] =
    &["area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta", "source", "track", "wbr"];

/// Elements whose start tag ends an open paragraph.
const ENDS_PARAGRAPH: &[&str] = &[
    "address",
    "article",
    "aside",
    "blockquote",
    "details",
    "div",
    "dl",
    "fieldset",
    "figcaption",
    "figure",
    "footer",
    "form",
    "h1",
    "h2",
    "h3",
    "h4",
    "h5",
    "h6",
    "header",
    "hgroup",
    "hr",
    "main",
    "menu",
    "nav",
    "ol",
    "p",
    "pre",
    "search",
    "section",
    "table",
    "ul",
];

/// The elements a start tag ends when they are open, and the ones that stop looking for them.
fn ends(name: &str) -> (&'static [&'static str], &'static [&'static str]) {
    match name {
        "li" => (&["li"], &["ol", "ul", "menu"]),
        "dt" | "dd" => (&["dt", "dd"], &["dl"]),
        "td" | "th" => (&["td", "th"], &["tr", "table"]),
        "tr" => (&["tr"], &["table"]),
        "tbody" | "thead" | "tfoot" => (&["tbody", "thead", "tfoot"], &["table"]),
        "option" => (&["option"], &["select"]),
        // The end tag of `head` can be left out.
        "body" => (&["head"], &[]),
        _ => (&[], &[]),
    }
}

/// Puts elements into a tree as the HTML standard's parser does for a page without errors.
struct Builder {
    open: Vec<Element>,
}

impl Builder {
    fn add(&mut self, node: Node) {
        self.open.last_mut().expect("the document stays open").children.push(node);
    }

    /// Close the innermost open element.
    fn close(&mut self) {
        let element = self.open.pop().expect("an open element");
        self.add(Node::Element(element));
    }

    /// The place of the innermost open element named `names`, unless one of `stops` is inside it.
    fn find(&self, names: &[&str], stops: &[&str]) -> Option<usize> {
        for (i, element) in self.open.iter().enumerate().skip(1).rev() {
            if names.contains(&element.name.as_str()) {
                return Some(i);
            }
            if stops.contains(&element.name.as_str()) {
                return None;
            }
        }
        None
    }

    fn close_to(&mut self, at: usize) {
        while self.open.len() > at {
            self.close();
        }
    }

    fn start(&mut self, name: &str, attributes: Vec<(String, String)>, closed: bool) {
        if ENDS_PARAGRAPH.contains(&name)
            && let Some(at) = self.find(&["p"], &["table", "td", "th", "button", "li", "div", "dd"])
        {
            self.close_to(at);
        }
        let (names, stops) = ends(name);
        if let Some(at) = self.find(names, stops) {
            self.close_to(at);
        }
        self.open.push(Element { name: name.to_string(), attributes, children: vec![] });
        if closed || VOID.contains(&name) {
            self.close();
        }
    }

    fn end(&mut self, name: &str) {
        // An end tag without its start tag, such as `</p>` after a list, says nothing here.
        if let Some(at) = self.find(&[name], &[]) {
            self.close_to(at);
        }
    }
}

/// The characters that references stand for. Others are left as they are written.
const REFERENCES: &[(&str, &str)] = &[
    ("lt", "<"),
    ("gt", ">"),
    ("amp", "&"),
    ("quot", "\""),
    ("apos", "'"),
    ("nbsp", " "),
    ("minus", "−"),
    ("times", "×"),
    ("rarr", "→"),
    ("laquo", "«"),
    ("raquo", "»"),
    ("hellip", "…"),
    ("ndash", "–"),
    ("mdash", "—"),
    ("lsquo", "‘"),
    ("rsquo", "’"),
    ("ldquo", "“"),
    ("rdquo", "”"),
];

/// A text with its character references replaced.
fn decode(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(at) = rest.find('&') {
        out.push_str(&rest[..at]);
        rest = &rest[at..];
        let reference = rest[1..].find(';').map(|end| &rest[1..=end]);
        let found = reference.and_then(|name| {
            let code = name.strip_prefix('#')?;
            let number = match code.strip_prefix(['x', 'X']) {
                Some(hex) => u32::from_str_radix(hex, 16).ok()?,
                None => code.parse().ok()?,
            };
            char::from_u32(number).map(String::from)
        });
        let found = found.or_else(|| {
            let row = REFERENCES.iter().find(|(name, _)| Some(*name) == reference)?;
            Some(row.1.to_string())
        });
        match (found, reference) {
            (Some(text), Some(name)) => {
                out.push_str(&text);
                rest = &rest[name.len() + 2..];
            }
            _ => {
                out.push('&');
                rest = &rest[1..];
            }
        }
    }
    out.push_str(rest);
    out
}

/// The attributes in a start tag, after its name.
fn attributes(text: &str) -> Vec<(String, String)> {
    let mut out = Vec::new();
    let mut rest = text.trim_start();
    while !rest.is_empty() {
        let end = rest.find(|c: char| c == '=' || c.is_whitespace()).unwrap_or(rest.len());
        let name = rest[..end].to_ascii_lowercase();
        rest = rest[end..].trim_start();
        let mut value = "";
        if let Some(after) = rest.strip_prefix('=') {
            let after = after.trim_start();
            let quote = after.chars().next().filter(|c| matches!(c, '"' | '\''));
            let (start, end) = match quote {
                Some(quote) => (1, after[1..].find(quote).map_or(after.len(), |end| end + 1)),
                None => (0, after.find(char::is_whitespace).unwrap_or(after.len())),
            };
            value = &after[start..end];
            rest = after.get(end + start..).unwrap_or("").trim_start();
        }
        if !name.is_empty() {
            out.push((name, decode(value)));
        } else if rest.len() == text.len() {
            break;
        }
    }
    out
}

/// Where a tag ends: the `>` that is not in an attribute's value.
fn tag_end(rest: &str) -> Option<usize> {
    let mut quote = None;
    for (i, c) in rest.char_indices() {
        match (quote, c) {
            (None, '>') => return Some(i),
            (None, '"' | '\'') if rest[..i].trim_end().ends_with('=') => quote = Some(c),
            (Some(open), c) if open == c => quote = None,
            _ => {}
        }
    }
    None
}

/// Read a page.
pub fn page(text: &str) -> Result<Element> {
    let root = Element { name: "#document".to_string(), attributes: vec![], children: vec![] };
    let mut builder = Builder { open: vec![root] };
    let mut rest = text;
    while !rest.is_empty() {
        let at = rest.find('<').unwrap_or(rest.len());
        if at > 0 {
            builder.add(Node::Text(decode(&rest[..at]).into()));
            rest = &rest[at..];
            continue;
        }
        if let Some(comment) = rest.strip_prefix("<!--") {
            let end = comment.find("-->").context("a comment without end")?;
            rest = &comment[end + 3..];
            continue;
        }
        let end =
            tag_end(rest).with_context(|| format!("a tag without end: {}", &rest[..40.min(rest.len())]))?;
        let tag = &rest[1..end];
        rest = &rest[end + 1..];
        if tag.starts_with(['!', '?']) {
            continue;
        }
        if let Some(name) = tag.strip_prefix('/') {
            builder.end(&name.trim().to_ascii_lowercase());
            continue;
        }
        let closed = tag.ends_with('/') && !tag.contains("=\"") && !tag.contains('=');
        let tag = tag.strip_suffix('/').filter(|_| closed).unwrap_or(tag);
        let end = tag.find(char::is_whitespace).unwrap_or(tag.len());
        let name = tag[..end].to_ascii_lowercase();
        builder.start(&name, attributes(&tag[end..]), closed);
        if matches!(name.as_str(), "script" | "style") {
            let end = rest.find(&format!("</{name}")).context("a script without end")?;
            builder.add(Node::Text(rest[..end].to_string().into()));
            rest = &rest[end..];
        }
    }
    builder.close_to(1);
    Ok(builder.open.pop().expect("the document"))
}

/// One step: its line of prose, and the steps under it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Step {
    /// What other steps call it that jump to it: “loop” of “_Loop_: If _x_ …”.
    pub label: Option<String>,
    pub text: Text,
    pub body: Vec<Step>,
}

/// An algorithm as the standard writes it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Algorithm {
    /// The paragraph that introduces it.
    pub intro: Text,
    /// The steps of the list after it. A note can divide the list in two.
    pub steps: Vec<Step>,
    /// What the block of the algorithm says after its list.
    pub after: Vec<Text>,
}

/// Turns markup into prose.
#[derive(Default)]
struct Writer {
    out: String,
    /// Where the links lead, in the order in which they start.
    targets: Vec<String>,
    /// The pieces of the page that it has written.
    from: Vec<usize>,
}

/// Stand around the text of a `<code>` until the quotation marks around it are seen.
const CODE: [char; 2] = ['\u{1}', '\u{2}'];

/// Stand around the text of a link, and around a definition, whose target has `DEFINES` in front.
const LINK: [char; 2] = ['\u{3}', '\u{4}'];

/// In front of an id, where the text is the definition with this id and not a link to it.
pub const DEFINES: &str = "=";

/// A text with single spaces. One in front of a link's words is in front of the link, and one after them is after it.
fn single_spaces(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    // Whether there was a space since the last word, and whether the text has one there already.
    let (mut space, mut written) = (false, true);
    for c in text.chars() {
        if c.is_whitespace() {
            space = true;
            continue;
        }
        if space && !written && c != LINK[1] {
            out.push(' ');
            written = true;
        }
        out.push(c);
        if !LINK.contains(&c) {
            (space, written) = (false, false);
        }
    }
    out
}

/// A text with something replaced, wherever links start or end in it: those that start there start before what takes its place, and
/// those that end there end after it.
fn replaced(text: &str, from: &str, to: &str) -> String {
    let Some(first) = from.chars().next() else { return text.to_string() };
    // Most texts do not have it, and links are between its letters only where these are.
    if !from.chars().all(|c| text.contains(c)) {
        return text.to_string();
    }
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(start) = rest.find(first) {
        out.push_str(&rest[..start]);
        rest = &rest[start..];
        match at_the_start(rest, from) {
            Some((end, [opened, closed])) => {
                out.extend(std::iter::repeat_n(LINK[0], opened));
                out.push_str(to);
                out.extend(std::iter::repeat_n(LINK[1], closed));
                rest = &rest[end..];
            }
            None => {
                out.push(first);
                rest = &rest[first.len_utf8()..];
            }
        }
    }
    out.push_str(rest);
    out
}

/// Where some words end that a text starts with, and how many marks where links start and end are between them.
fn at_the_start(text: &str, words: &str) -> Option<(usize, [usize; 2])> {
    let mut inside = [0, 0];
    let mut wanted = words.chars().peekable();
    for (at, c) in text.char_indices() {
        let Some(next) = wanted.peek() else { return Some((at, inside)) };
        match LINK.iter().position(|mark| *mark == c).filter(|_| at > 0) {
            Some(mark) => inside[mark] += 1,
            None if c == *next => drop(wanted.next()),
            None => return None,
        }
    }
    wanted.peek().is_none().then_some((text.len(), inside))
}

/// A text without the marks of code around what has marks of its own: `<code>[[slot]]</code>` and `<code>"value"</code>`.
fn without_code_marks(text: &str) -> String {
    let [open, close] = CODE;
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(start) = rest.find(open) {
        let Some(end) = rest[start..].find(close).map(|end| start + end) else { break };
        let inside = &rest[start + open.len_utf8()..end];
        let plain: String = inside.chars().filter(|c| !LINK.contains(c)).collect();
        let name = plain.strip_prefix("[[").and_then(|rest| rest.strip_suffix("]]"));
        let is_slot = name.is_some_and(|name| !name.is_empty() && !name.contains(['[', ']', '.', '`']));
        let value = plain.strip_prefix('"').and_then(|rest| rest.strip_suffix('"'));
        let is_value = value.is_some_and(|value| !value.contains('"'));
        out.push_str(&rest[..start]);
        if is_slot || is_value {
            out.push_str(inside);
        } else {
            out.push_str(&rest[start..end + close.len_utf8()]);
        }
        rest = &rest[end + close.len_utf8()..];
    }
    out.push_str(rest);
    out
}

/// The alias of a `<var>`, whose text can have several words: `legacyTargetOverrideFlag`.
pub fn alias(text: &str) -> String {
    let mut out = String::new();
    // `timezone<sub>hours</sub>`, `x<sup>'</sup>`: the marks are no part of the name.
    let text = ["<sub>", "</sub>", "<sup>", "</sup>"]
        .iter()
        .fold(text.to_string(), |text, mark| text.replace(mark, " "));
    // `top-level browsing contexts`, `pending_list`: a name in the notation has letters and digits.
    for (i, word) in text
        .split(|c: char| c.is_whitespace() || matches!(c, '-' | '_'))
        .filter(|w| !w.is_empty())
        .enumerate()
    {
        let mut chars = word.chars();
        match chars.next() {
            Some(first) if i > 0 => out.extend(first.to_uppercase().chain(chars)),
            _ => out.push_str(word),
        }
    }
    // `2dTransform`: a name does not start with a digit.
    if out.starts_with(|c: char| c.is_ascii_digit()) {
        out.insert_str(0, "the");
    }
    // “Called on: `GPUBuffer` _this_” (WebGPU §5.2): the object that a member is asked of.
    if out == "this" {
        return "thisObject".to_string();
    }
    // The notation keeps these words for itself.
    if matches!(out.as_str(), "is" | "this" | "not" | "if" | "new" | "null" | "true" | "false" | "undefined")
    {
        out.push_str("Value");
    }
    out
}

/// Whether an element holds nothing that belongs to the step around it: notes, examples and
/// references to the list of standards.
pub(crate) fn aside(element: &Element) -> bool {
    is_a_note(element) || is_a_remark(element)
}

/// Whether an element is a warning or an open question of the text, a figure with its caption, or an aside. It is no part of the step around it,
/// and a unit of its own: only notes and examples are said to ask for nothing. Such words inside of a sentence belong to it: “…, <span
/// class=XXX>converted to an `Authorization` value</span>”.
fn is_a_remark(element: &Element) -> bool {
    matches!(element.name.as_str(), "figure" | "aside")
        || ["warning", "XXX", "issue"].iter().any(|class| element.has_class(class)) && !is_inline(element)
}

/// Whether an element is only for the reader, or a reference to the list of standards.
pub fn is_a_note(element: &Element) -> bool {
    // Which browsers have something stands beside a text, in a box of MDN: `mdn` where ReSpec has made it, `mdn-anno` in others.
    let class = ["note", "tablenote", "example", "domintro", "mdn-anno", "mdn"];
    let href = element.attribute("href");
    class.iter().any(|c| element.has_class(c))
        || href.starts_with("#biblio-")
        || href.starts_with("#refs")
        || (element.name == "a" && element.has_class("self-link"))
}

/// Whether an element of code has a name of the prose in it.
fn holds_a_name(element: &Element) -> bool {
    element
        .children
        .iter()
        .any(|node| matches!(node, Node::Element(child) if child.name == "var" || holds_a_name(child)))
}

/// Whether code is about a member of something: `options.publicKey`, `key.[[type]]`, `Get(o, name)`. `Promise<T>` and `T?` are types.
fn is_a_path(element: &Element) -> bool {
    let fits = |text: &str| !text.contains(['<', '>', '?', '{', '}', '=', ';', '/']) && !text.contains("...");
    element.children.iter().all(|node| match node {
        Node::Text(text) => fits(text),
        Node::Element(child) => is_a_path(child),
    })
}

impl Writer {
    fn nodes(&mut self, nodes: &[Node]) {
        for node in nodes {
            self.node(node);
        }
    }

    fn node(&mut self, node: &Node) {
        let element = match node {
            Node::Text(text) => {
                self.from.push(text.number);
                return self.out.push_str(text);
            }
            Node::Element(element) => element,
        };
        if aside(element) {
            return;
        }
        match element.name.as_str() {
            "var" => {
                let mut inner = Writer::default();
                inner.nodes(&element.children);
                self.from.append(&mut inner.from);
                self.out.push_str(&format!("_{}_", alias(&inner.finish())));
            }
            "a" if !element.attribute("href").is_empty() => {
                self.link(element.attribute("href").to_string(), &element.children);
            }
            "dfn" => {
                // The id can be on the element around the words, or on one in them.
                let id = own_ids(element).into_iter().chain(ids_in(element)).next().unwrap_or_default();
                self.link(format!("{DEFINES}{id}"), &element.children);
            }
            // `<code><var>options</var>.<code>publicKey</code></code>`: a name in it is no code, and the others are.
            "code" if holds_a_name(element) && is_a_path(element) => self.code_with_names(element),
            "code" if !self.out.trim_end_matches(LINK).ends_with(CODE[0]) => {
                self.out.push(CODE[0]);
                self.nodes(&element.children);
                self.out.push(CODE[1]);
            }
            name @ ("sub" | "sup") => {
                self.out.push_str(&format!("<{name}>"));
                self.nodes(&element.children);
                self.out.push_str(&format!("</{name}>"));
            }
            "br" => self.out.push(' '),
            // The symbols of a grammar in a sentence, as Web IDL has them: |InterfaceRest|, |identifier| and `interface`.
            "emu-nt" => self.between("|", &element.children),
            "emu-t" if element.has_class("regex") => self.between("|", &element.children),
            "emu-t" => {
                self.out.push(CODE[0]);
                self.nodes(&element.children);
                self.out.push(CODE[1]);
            }
            _ => self.nodes(&element.children),
        }
    }

    /// Something in its marks. A link around all of it stays around them.
    fn between(&mut self, mark: &str, nodes: &[Node]) {
        match nodes {
            [Node::Element(link)] if link.name == "a" && !link.attribute("href").is_empty() => {
                let mark = || Node::Text(mark.to_string().into());
                let marked: Vec<Node> =
                    [mark()].into_iter().chain(link.children.iter().cloned()).chain([mark()]).collect();
                self.link(link.attribute("href").to_string(), &marked);
            }
            nodes => {
                self.out.push_str(mark);
                self.nodes(nodes);
                self.out.push_str(mark);
            }
        }
    }

    fn code_with_names(&mut self, element: &Element) {
        for node in &element.children {
            match node {
                Node::Text(text) => {
                    self.from.push(text.number);
                    let is_name = |c: char| c.is_ascii_alphanumeric() || matches!(c, '_' | '$' | '-');
                    let mut rest = text.as_str();
                    let mut in_slot = false;
                    while !rest.is_empty() {
                        let len = rest.find(|c| !is_name(c)).unwrap_or(rest.len());
                        let (name, after) = rest.split_at(len);
                        let is_code = name.starts_with(|c: char| c.is_ascii_alphabetic())
                            && !in_slot
                            && !self.out.ends_with('"');
                        match is_code {
                            true => {
                                self.out.extend([CODE[0].to_string(), name.to_string(), CODE[1].to_string()])
                            }
                            false => self.out.push_str(name),
                        }
                        let between = after.find(is_name).unwrap_or(after.len());
                        let (between, after) = after.split_at(between);
                        in_slot = between.ends_with("[[") || in_slot && !between.starts_with("]]");
                        self.out.push_str(between);
                        rest = after;
                    }
                }
                Node::Element(inner) if inner.name == "code" || holds_a_name(inner) => self.node(node),
                Node::Element(inner) if inner.name == "var" => self.node(node),
                Node::Element(_) => {
                    let mut inner = Element { name: "code".to_string(), ..Element::default() };
                    inner.children.push(node.clone());
                    self.node(&Node::Element(inner));
                }
            }
        }
    }

    fn link(&mut self, target: String, nodes: &[Node]) {
        let start = self.out.len();
        self.targets.push(target);
        self.out.push(LINK[0]);
        self.nodes(nodes);
        // A link around nothing, such as an anchor, is none.
        if self.out[start..].trim_matches(|c: char| c.is_whitespace() || c == LINK[0]).is_empty() {
            self.targets.pop();
            self.out.remove(start);
            return;
        }
        self.out.push(LINK[1]);
    }

    /// The prose: single spaces, straight apostrophes, String values and code in their marks.
    fn finish(self) -> Text {
        let text = single_spaces(&self.out).replace(['’', '‘'], "'");
        let [open, close] = CODE;
        let text = without_code_marks(&text);
        let text = replaced(&replaced(&text, &format!("\"{open}"), "\""), &format!("{close}\""), "\"");
        // One page has the marks of code as they were in its source.
        let text = replaced(&replaced(&text, "\"`", "\""), "`\"", "\"");
        let mut out = String::new();
        let mut quoted = false;
        let mut chars = text.chars().peekable();
        while let Some(c) = chars.next() {
            // `U+0022 (")`: the character itself, and no quotation starts.
            if c == '"' && out.ends_with('(') && chars.peek() == Some(&')') {
                out.push(c);
                continue;
            }
            match c {
                '"' if quoted => out.push_str("\"*"),
                '"' => out.push_str("*\""),
                _ if c == open || c == close => out.push('`'),
                _ => out.push(c),
            }
            quoted ^= c == '"';
        }
        // Web IDL writes the names of intrinsics as code: `%Promise%`, [[`%Function.prototype%`]].
        if out.contains('%') {
            for (from, to) in [("[[`%", "[[%"), ("%`]]", "%]]"), ("`%", "%"), ("%`", "%")] {
                out = replaced(&out, from, to);
            }
        }
        // What a removed reference leaves in front of a full stop.
        for (from, to) in [(".", " ."), (",", " ,"), (":", " :")] {
            out = replaced(&out, to, from);
        }
        // The links by their places, without the marks for them.
        let mut words = String::new();
        let mut links: Vec<Link> = Vec::new();
        let mut open = Vec::new();
        let mut targets = self.targets.into_iter();
        for c in out.chars() {
            if c == LINK[0] {
                open.push(links.len());
                let target = targets.next().unwrap_or_default();
                links.push(Link { start: words.len(), end: words.len(), target });
            } else if c == LINK[1] {
                if let Some(link) = open.pop() {
                    links[link].end = words.len();
                }
            } else {
                words.push(c);
            }
        }
        links.retain(|link| link.end > link.start);
        Text::new(words, links).trimmed()
    }
}

/// The words of some nodes, without notes.
pub(crate) fn words_of(nodes: &[Node]) -> String {
    prose(nodes).trim().to_string()
}

fn prose(nodes: &[Node]) -> Text {
    prose_of(nodes)
}

/// The same for some of the nodes of an element.
fn prose_of<'a>(nodes: impl IntoIterator<Item = &'a Node>) -> Text {
    let mut writer = Writer::default();
    nodes.into_iter().for_each(|node| writer.node(node));
    let from = std::mem::take(&mut writer.from);
    writer.finish().published(from)
}

/// Whether an element's content is on a line of its own.
pub(crate) fn is_block(element: &Element) -> bool {
    ENDS_PARAGRAPH.contains(&element.name.as_str()) || matches!(element.name.as_str(), "li" | "dt" | "dd")
}

/// What a step does for each thing it names can stand on the same line: `For each x of xs: do y.` The
/// head, and the step after the colon with a capital first letter.
fn split_inline(text: &Text) -> Option<(Text, Text)> {
    // `If c, then for each x of xs:` with the loop's steps under it.
    if (text.starts_with("If ") || text.starts_with("Otherwise, if "))
        && let Some(at) = text.find(", then for each ")
    {
        let rest = text.slice(at + ", then ".len(), text.len());
        return Some((Text::of(&[&text.slice(0, at), &":"]), rest.capital()));
    }
    // `For each _key_ → _value_ of _map_, _s_.`
    if text.starts_with("For each ")
        && let Some(at) = text
            .find(", ")
            .filter(|at| text[..*at].contains(" → ") && !text[..*at].contains(':') && !text.ends_with(':'))
    {
        return Some((
            Text::of(&[&text.slice(0, at), &":"]),
            text.slice(at + ", ".len(), text.len()).capital(),
        ));
    }
    if !["For each ", "While "].iter().any(|start| text.starts_with(start)) {
        return None;
    }
    let mut depth = 0;
    for (i, c) in text.char_indices() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            // “For each _x_ in _xs_, if: ↪”: the cases under it are the steps of the loop, and nothing stands behind the colon.
            ':' if depth == 0 && text[i + 1..].starts_with(' ') && text[i + 1..].trim() != cases::GOES_ON => {
                return Some((text.slice(0, i + 1), text.slice(i + 1, text.len()).trimmed().capital()));
            }
            _ => {}
        }
    }
    None
}

/// The words that a step starts with: what it does, or when.
const DOES: &str = "abort acquire add adjust advance after align allocate append apply as ask assert assess assign associate assume attach attempt authenticate \
     before begin bind blend block blur both bound bring broadcast build cache calculate call cancel canonicalize capture cease center change \
     check choose clamp clean clear clip clone close collapse collect combine commit compare compile complete composite compute concatenate \
     configure connect consider construct consult consume continue contribute convert convey copy count create crop cut deactivate decode decrease \
     decrement decrypt define deflate delay delete deliver deny dereference derive deserialize destroy detach detect determine dim disable discard \
     discover disentangle dismiss dispatch display distribute divide do draw drop either eliminate else embed emit enable encapsulate encode \
     encrypt end enforce enqueue ensure entangle enter erase escape establish estimate evaluate examine exchange execute exit expand expose extend \
     extract fetch fill filter find finish fire flatten float flush focus follow for format forward free gather generate get given go grow guess \
     halt handle hash hide hit identify if ignore implement import in include incorporate increase increment indicate inflate inform inherit \
     initialize inline insert inspect instantiate interpret intersect invalidate invoke issue iterate join jump justify keep label launch lay \
     leave let lex limit link list load lock look lower make map mark mask match maximize measure merge minimize modify monitor move multiply \
     navigate negate negotiate normalize note notify observe obtain offer offset omit on once open optionally order otherwise overlay pad paint \
     parse partition pass pause peek perform permit persist pick place play pop position pre-process premultiply prepare prepend present preserve \
     proceed process produce project prompt propagate prove prune publish push put quantize query queue raise randomize rank rasterize reach react \
     read rebuild receive recompute reconstruct record redirect reduce refer reflect refresh regard regenerate register reify reject relayout \
     release relocate remember remove rename render reorder repaint repeat replace report represent request resample reserve reset resize resolve \
     respond restore resume rethrow retrieve retry return reuse reverse revert revoke rewrite rotate round route run sample save scale scan \
     schedule scroll seal search seek segment select send serialize set share shift show shrink sign signal simplify size skip snap snapshot sort \
     spin splice split spread stack start step stop store stretch strip stroke style subdivide submit subscribe substitute subtract sum suppress \
     surface suspend swap switch sync synchronize tag take tear terminate test then throttle throw tile toggle tokenize touch trace track transfer \
     transform transition translate traverse treat trigger trim try turn typecheck unblock uncheck undo unfocus unify union unless unlink unload \
     unlock unregister unset unwrap update upgrade upload upon use validate vary verify visit wait wake walk warn weight when whenever wherever \
     while wrap write yield zero";

/// Whether one of some steps, or one under them, says that something is done. The items of a list of parameters, of the parts of a string or of
/// conditions do not: “A U+003C LESS-THAN SIGN character (<).” (HTML §13.1.2.1), “the local time is less than the before-active boundary time” (Web
/// Animations §4.5.5).
/// Whether a paragraph says that something is done.
pub(crate) fn does_something(nodes: &[Node]) -> bool {
    do_something(&item_steps(nodes))
}

fn do_something(steps: &[Step]) -> bool {
    let does = |step: &Step| {
        let text: &str = &step.text;
        let text = text.trim_start_matches(['⌛', '↪', '(', '“', '"', '•', '*', ' ']);
        // “Fetch request: If …”
        let after = text.split_once(": ").filter(|(name, _)| name.len() < 48).map(|(_, rest)| rest);
        [Some(text), after].into_iter().flatten().any(|text| {
            let lower = text.to_lowercase();
            // “Optionally, a U+002D HYPHEN-MINUS character (-).” (HTML §2.3.4.3), “Either a … or a …” are parts of a string.
            let said = lower.trim_start_matches("optionally, ").trim_start_matches("optionally ");
            let word = said.split([' ', '.', ',', ':', ';']).next().unwrap_or("");
            let next = said.split(' ').nth(1).unwrap_or("");
            // “If _second_ is nonzero, or optionally if …:” (HTML §2.3.5.4) only says when there is what stands under it.
            let is_condition = word == "if" && text.ends_with(':') && lower.contains("optionally");
            let is_part = matches!(word, "either" | "both") && matches!(next, "a" | "an" | "of")
                || word == "optionally:";
            let someone = [
                "the user agent",
                "user agent",
                "the ua ",
                "the implementation",
                "implementations ",
                "this algorithm",
                "this step",
                "the browser",
                "the client ",
            ];
            text.is_empty()
                || !is_condition
                    && !is_part
                    && !(word == "once" && next == "or")
                    && DOES.split_whitespace().any(|known| known == word)
                || someone.iter().any(|who| lower.starts_with(who))
        })
    };
    steps.iter().any(|step| does(step) || do_something(&step.body))
}

/// The words with which a step says where to go on.
pub const JUMPS: &[&str] = &["jump", "return", "go", "skip", "move", "continue", "proceed", "goto"];

/// The step that some words name without a “labeled”: “jump down to the failed with elements step below” (HTML §4.8.11.5).
fn jump_to_a_named_step(lower: &str) -> Option<(usize, usize, String)> {
    const PLACES: &[&str] = &[
        "next",
        "previous",
        "last",
        "first",
        "following",
        "appropriate",
        "final",
        "second",
        "remaining",
        "above",
        "below",
    ];
    for (start, words) in lower.match_indices(" to the ") {
        let Some(verb) = JUMPS.iter().find_map(|verb| {
            [verb.to_string(), format!("{verb} back"), format!("{verb} down")]
                .iter()
                .find(|said| lower[..start].ends_with(said.as_str()))
                .map(|said| start - said.len())
                .filter(|at| *at == 0 || lower[..*at].ends_with(' '))
        }) else {
            continue;
        };
        let rest = &lower[start + words.len()..];
        let Some(end) = rest.find(" step").filter(|end| {
            let name = &rest[..*end];
            !name.contains(['.', ',', ':', ';'])
                && name.split(' ').count() < 7
                && !name.split(' ').next().is_some_and(|word| PLACES.contains(&word))
                && !name.split(' ').any(|word| word == "step" || word == "of")
        }) else {
            continue;
        };
        let after = &rest[end + " step".len()..];
        if after.starts_with(|c: char| c.is_ascii_alphanumeric())
            || after.starts_with(" labeled")
            || after.starts_with(" labelled")
        {
            continue;
        }
        let place =
            [" above", " below"].iter().find(|word| after.starts_with(**word)).map_or(0, |word| word.len());
        let name = label_of(&rest[..end]);
        return Some((verb, start + words.len() + end + " step".len() + place, name));
    }
    None
}

/// The step that “the rest of this algorithm starting with the step labeled _Fetch_” (HTML §4.8.8) starts with.
fn starting_with(text: &str) -> Option<String> {
    let words = "starting with the step labeled ";
    let rest = &text[text.find(words)? + words.len()..];
    Some(label_of(&rest[..rest.find(['.', ',']).unwrap_or(rest.len())]))
}

/// The name of the step that some words say to go to, with the place where they start and end: “jump to the step below labeled
/// _fallback_” (HTML §4.8.7), “continue with the steps labeled *property loop*”.
pub fn jump(text: &str) -> Option<(usize, usize, String)> {
    let lower = text.to_ascii_lowercase();
    if ![" labeled ", " labelled ", " marked "].iter().any(|word| lower.contains(word)) {
        return jump_to_a_named_step(&lower);
    }
    let at = [" labeled ", " labelled ", " marked "]
        .iter()
        .find_map(|word| lower.find(word).map(|at| at + word.len()))?;
    let start = lower[..at]
        .rfind(" to the ")
        .or_else(|| lower[..at].rfind(" with the "))
        .or_else(|| lower[..at].rfind(" at the "))?;
    // `jump back`, `return`, …: the verb is one of the two words in front of it.
    let verbs = lower[..start].char_indices().filter(|(i, _)| *i == 0 || lower[..*i].ends_with(' '));
    let verb = verbs
        .map(|(i, _)| i)
        .rfind(|i| JUMPS.iter().any(|verb| lower[*i..start].split(' ').next() == Some(verb)))?;
    if lower[verb..start].split(' ').count() > 2
        || !["step", "steps", "substep", "algorithm"].iter().any(|word| lower[start..at].contains(word))
    {
        return None;
    }
    let rest = &text[at..];
    let mut end = rest.len();
    for stop in [
        " above",
        " below",
        " in these ",
        " in the ",
        " without ",
        " and ",
        " (",
        " again",
        " instead",
        ".",
        ",",
        ";",
        ":",
    ] {
        end = end.min(rest.find(stop).unwrap_or(rest.len()));
    }
    let mut after = at + end;
    // “… below”, “… above” say nothing more than the label.
    for word in [" above", " below", " in these substeps"] {
        if text[after..].starts_with(word) {
            after += word.len();
        }
    }
    let name = label_of(&rest[..end]);
    (!name.is_empty()).then_some((verb, after, name))
}

/// A label without its marks: `*fallback*`, “Base mode”.
pub fn label_of(text: &str) -> String {
    text.chars()
        .filter(|c| !matches!(c, '*' | '_' | '`' | '"' | '“' | '”'))
        .collect::<String>()
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
        .to_lowercase()
}

/// Take the labels off the steps that others jump to: “_Loop_: If _x_ …” is a step with the label `loop`.
fn with_labels(mut steps: Vec<Step>) -> Vec<Step> {
    fn targets(steps: &[Step], out: &mut BTreeSet<String>) {
        for step in steps {
            let mut rest: &str = &step.text;
            while let Some((_, end, name)) = jump(rest) {
                out.insert(name);
                rest = &rest[end..];
            }
            out.extend(starting_with(&step.text));
            targets(&step.body, out);
        }
    }
    fn take(steps: &mut Vec<Step>, names: &BTreeSet<String>) {
        let mut out: Vec<Step> = Vec::new();
        for mut step in std::mem::take(steps) {
            take(&mut step.body, names);
            let text = &*step.text;
            let is_named_by_its_words = names.contains(&label_of(text.trim_end_matches('.')));
            let found = text.find(':').map(|end| (end, label_of(&text[..end]))).filter(|(_, name)| {
                let short: String = name.split(' ').collect();
                names.contains(name) || names.iter().any(|known| known.replace(' ', "") == short)
            });
            if let Some((end, name)) = found {
                let start = step.text.len() - text.len() + end + 1;
                let name = names.get(&name).cloned().unwrap_or_else(|| {
                    let short: String = name.split(' ').collect();
                    names.iter().find(|known| known.replace(' ', "") == short).cloned().unwrap_or(name)
                });
                let rest = step.text.slice(start, step.text.len()).trimmed().capital();
                // “Loop:” over some steps: the first of them has the label.
                if rest.is_empty() && !step.body.is_empty() {
                    let mut inner = std::mem::take(&mut step.body);
                    inner[0].label = Some(name);
                    inner[0].text = Text::of(&[&step.text.nothing(), &inner[0].text]);
                    out.extend(inner);
                    continue;
                }
                step = Step { label: Some(name), ..one_line(&rest) }.with(step.body);
            } else if is_named_by_its_words {
                // “the step labeled _Let mode be remote_” is “Let _mode_ be _remote_.” (HTML §4.8.11.5)
                step.label = Some(label_of(step.text.trim_end_matches('.')));
            }
            out.push(step);
        }
        *steps = out;
    }
    let mut names = BTreeSet::new();
    targets(&steps, &mut names);
    if !names.is_empty() {
        take(&mut steps, &names);
    }
    steps
}

impl Step {
    /// The step with other steps under it, behind those that its line has.
    fn with(mut self, body: Vec<Step>) -> Step {
        self.body.extend(body);
        self
    }
}

/// The steps of the list at `place`, and the place after them. When there are only notes between it and another list, that one
/// goes on with it.
fn steps_of(nodes: &[Node], place: usize) -> (Vec<Step>, usize) {
    let (mut out, mut next) = (Vec::new(), place);
    for (i, node) in nodes.iter().enumerate().skip(place) {
        match node {
            Node::Text(text) if text.trim().is_empty() => {}
            Node::Element(element) if element.name == "ol" && !aside(element) => {
                out.extend(steps(element));
                next = i + 1;
            }
            Node::Element(element) if aside(element) => {}
            _ => break,
        }
    }
    (with_labels(out), next)
}

/// The id of an element, if it has one.
fn own_ids(element: &Element) -> Vec<String> {
    let id = element.attribute("id");
    if id.is_empty() { vec![] } else { vec![id.to_string()] }
}

/// The ids in an element: those of definitions first.
fn ids_in(element: &Element) -> Vec<String> {
    fn go(element: &Element, definitions: &mut Vec<String>, others: &mut Vec<String>) {
        match element.name == "dfn" {
            true => definitions.extend(own_ids(element)),
            false => others.extend(own_ids(element)),
        }
        for node in &element.children {
            if let Node::Element(child) = node {
                go(child, definitions, others);
            }
        }
    }
    let (mut definitions, mut others) = (vec![], vec![]);
    go(element, &mut definitions, &mut others);
    definitions.extend(others);
    definitions
}

/// The paragraphs among some nodes, without notes.
fn texts(nodes: &[Node]) -> Vec<Text> {
    item_steps(nodes).into_iter().map(|step| step.text).filter(|text| !text.is_empty()).collect()
}

/// The steps of a list in which a condition has the steps behind it for its own: “If _result_ is true, then”, with an empty line under it and the steps that it is about as the next items of the same list (UI Events' algorithms, §11.7 and §17.1).
fn under_an_open_condition(mut steps: Vec<Step>) -> Vec<Step> {
    let is_open =
        |step: &Step| step.body.is_empty() && step.text.starts_with("If ") && step.text.ends_with(", then");
    if let Some(at) = steps.iter().position(is_open)
        && at + 1 < steps.len()
    {
        let rest = steps.split_off(at + 1);
        steps[at].body = under_an_open_condition(rest);
    }
    steps
}

/// The steps of a list. The items of a `<ul>` under a step are part of its line, each after a `•`.
fn steps(list: &Element) -> Vec<Step> {
    let mut out = Vec::new();
    for node in &list.children {
        let Node::Element(item) = node else { continue };
        if item.name == "li" && !aside(item) {
            let first = out.len();
            out.extend(item_steps(&item.children));
            with_its_mark(item, out.get_mut(first));
        }
    }
    under_an_open_condition(out)
}

/// What has to be so keeps the mark of its point (`timelines.rs`).
fn with_its_mark(item: &Element, step: Option<&mut Step>) {
    if item.attributes.iter().any(|(name, _)| name == crate::timelines::REQUIRED)
        && let Some(step) = step
    {
        step.text = Text::of(&[&"• ", &step.text]).into_published();
    }
}

/// The step of an element's content; with what follows a list of steps, more than one.
fn step(nodes: &[Node]) -> Step {
    let mut found = item_steps(nodes).into_iter();
    let mut first = found.next().unwrap_or(Step { label: None, text: Text::default(), body: vec![] });
    for more in found {
        first.text = Text::of(&[&first.text, &" ", &more.text]).trimmed();
        first.body.extend(more.body);
    }
    first
}

/// Whether what an item says after the list of its condition is under the condition too: “If _x_ is null: … Return _y_.”
fn is_under(condition: &Step, next: &Step) -> bool {
    let starts = |step: &Step, words: &[&str]| words.iter().any(|word| step.text.starts_with(word));
    let line = condition.text.trim_end_matches(cases::GOES_ON).trim_end();
    let says = line.trim_end_matches([':', ',']);
    starts(condition, &["If ", "Otherwise, if ", "Else if ", "Else, if "])
        && !condition.body.is_empty()
        && says.len() < line.len()
        && !says.trim_end_matches(", then").contains(", then ")
        && !starts(next, &["If ", "Otherwise", "Else", "Then", "Finally", "In both cases", "In all cases"])
}

/// Whether points say what to do where the line in front of them holds, one for each case: each begins with a condition and ends with “return”, and the last one is for what is so otherwise, or for the
/// opposite of the first. “If _nested_ is true: • If _rule_ is valid …, return it. • Otherwise, return nothing.” (CSS Syntax §5.5.2), “• If _nested_ is true, … • If _nested_ is false, …” (§5.5.3)
fn are_steps_of_a_condition(lines: &[Text], items: &[Step]) -> bool {
    let is_condition = |line: &Text| line.starts_with("If ") && line.ends_with(':');
    let [first, last] = items else { return false };
    let condition =
        first.text.strip_prefix("If ").and_then(|rest| rest.split_once(", ")).map(|(condition, _)| condition);
    let is_the_opposite = condition.is_some_and(|condition| {
        let other = condition.strip_suffix(" is true").map(|subject| format!("If {subject} is false, "));
        other.is_some_and(|other| last.text.starts_with(&other))
    });
    let return_ = |item: &Step| item.text.contains("return ");
    lines.last().is_some_and(is_condition)
        && condition.is_some()
        && items.iter().all(return_)
        && (is_the_opposite || last.text.starts_with("Otherwise, return "))
}

/// The steps of one item of a list. What an item says after a list of its own is a step of its own:
/// `Run these steps while catching any exceptions: … If any of these steps threw an exception: …`
fn item_steps(nodes: &[Node]) -> Vec<Step> {
    steps_of_one(nodes, false)
}

/// The same for what stands under a case, where each paragraph is a step: what comes behind the list of a condition is under it in an item, and not here. “If the stack of open elements has a
/// `select` element in scope: … Reconstruct the active formatting elements, if any.” (HTML §13.2.6.4.7, a start tag `input`)
fn steps_of_one(nodes: &[Node], is_a_case: bool) -> Vec<Step> {
    let mut out = Vec::new();
    let mut lines: Vec<Text> = Vec::new();
    let mut inline: Vec<&Node> = Vec::new();
    let mut body = Vec::new();
    // What follows a step that says a value case by case: `Let _x_ be determined as follows:`
    let mut after = Vec::new();
    let finish = |lines: &mut Vec<Text>, body: &mut Vec<Step>, after: &mut Vec<Step>, out: &mut Vec<Step>| {
        // “⌛” in front of a step says that it is one of a synchronous section (HTML §8.1.7.3), which the step says that starts it.
        let line = Text::join(&std::mem::take(lines), " ");
        let start = if line.starts_with("⌛ ") { "⌛ ".len() } else { 0 };
        let mut line = one_line(&line.slice(start, line.len()));
        let body = std::mem::take(body);
        // The steps under a line belong to the last thing it opens: `If c, then for each x of xs:`
        let mut last = &mut line;
        while last.body.last().is_some_and(|step| step.text.ends_with(':')) {
            last = last.body.last_mut().expect("just seen");
        }
        last.body.extend(body);
        if !line.text.is_empty() || !line.body.is_empty() {
            // `Let steps be the following: … And then, if …:` goes on with those steps.
            match out.last_mut() {
                Some(before)
                    if line.text.starts_with("And then") || !is_a_case && is_under(before, &line) =>
                {
                    before.body.push(line)
                }
                _ => out.push(line),
            }
        }
        out.append(after);
    };
    let flush = |inline: &mut Vec<&Node>, lines: &mut Vec<Text>| {
        let text = prose_of(std::mem::take(inline));
        if !text.is_empty() {
            lines.push(text);
        }
    };
    let mut open: Vec<&Node> = nodes.iter().rev().collect();
    while let Some(node) = open.pop() {
        let element = match node {
            Node::Element(element) if is_block(element) => element,
            _ => {
                inline.push(node);
                continue;
            }
        };
        flush(&mut inline, &mut lines);
        if aside(element) || is_example(element) || is_around(element) {
            continue;
        }
        let is_said = lines.last().is_some_and(|line| line.ends_with(" }") && line.contains(", with { "));
        if (!body.is_empty() || is_said) && !matches!(element.name.as_str(), "ol" | "dl") {
            finish(&mut lines, &mut body, &mut after, &mut out);
        }
        match element.name.as_str() {
            "p" => {
                let text = prose(&element.children);
                if !text.is_empty() {
                    lines.push(text);
                }
            }
            "ol" => body.extend(steps(element)),
            // Points with steps under them are no part of the line: “React to _p_: • If _p_ was fulfilled, then: …”
            "ul" => match steps(element) {
                items if items.iter().any(|item| !item.body.is_empty()) => {
                    body.extend(items);
                }
                // “If _nested_ is true: • If _rule_ is valid in the current context, return it. • Otherwise, return nothing.” (CSS Syntax §5.5.2)
                items if are_steps_of_a_condition(&lines, &items) => body.extend(items),
                _ => lines.extend(points(element)),
            },
            // “Let _entry_ be a new session history entry, with” (HTML §7.3.1) its items.
            "dl" if element.has_class("props") => lines.push(props(element)),
            // “Let _settingsObject_ be a new environment settings object whose algorithms are defined as follows:” (HTML §11.3.1.3)
            "dl" if lines
                .first()
                .is_some_and(|line| line.ends_with(" whose algorithms are defined as follows:")) =>
            {
                let algorithm =
                    |case: Step| Step { label: None, text: Text::of(&[&case.text, &":"]), body: case.body };
                after.extend(cases_of(element).into_iter().map(algorithm));
            }
            "dl" => {
                let placed =
                    cases::placed(&Text::join(&lines, " "), cases_of(element), element.has_class("switch"));
                lines = vec![placed.line];
                body.extend(placed.under);
            }
            // A block of code is one piece of code in the line.
            "pre" => lines.extend(block_of_code(element)),
            "table" if cases::runs_a_cell(&Text::join(&lines, " ")) => {
                let placed = cases::cells(&Text::join(&lines, " "), cells(element));
                lines = vec![placed.line];
                body.extend(placed.under);
            }
            // A table's rows, each cell after a `|`: what it says is part of the step.
            "table" => lines.extend(rows(element)),
            // A `<div>` can hold anything, and so can a quotation or a section.
            _ => open.extend(element.children.iter().rev()),
        }
    }
    flush(&mut inline, &mut lines);
    finish(&mut lines, &mut body, &mut after, &mut out);
    out
}

/// A block of code as one piece of code, with the names that are marked in it, or nothing when it is empty.
fn block_of_code(element: &Element) -> Option<Text> {
    let text = prose(&element.children);
    let from = text.runs().iter().flat_map(|run| run.of.from.iter().copied()).collect();
    (!text.is_empty()).then(|| Text::from(format!("`{}`", text.replace('`', ""))).published(from))
}

/// All that some nodes say, in the order of their page: each point of a list after a `•`, a term after a `↪`, and what is under one behind it.
fn all_said(nodes: &[Node]) -> Text {
    let mut parts: Vec<Text> = Vec::new();
    let mut inline: Vec<&Node> = Vec::new();
    for node in nodes {
        let element = match node {
            Node::Element(element) if is_block(element) => element,
            _ => {
                inline.push(node);
                continue;
            }
        };
        parts.push(prose_of(std::mem::take(&mut inline)));
        if aside(element) || is_example(element) || is_around(element) {
            continue;
        }
        parts.push(match element.name.as_str() {
            "pre" => block_of_code(element).unwrap_or_default(),
            "table" => Text::join(&rows(element), " "),
            "li" => Text::of(&[&"• ", &all_said(&element.children)]),
            "dt" => Text::of(&[&"↪ ", &all_said(&element.children)]),
            _ => all_said(&element.children),
        });
    }
    parts.push(prose_of(inline));
    parts.retain(|part| !part.trim().is_empty());
    Text::join(&parts, " ")
}

/// The items that a new struct gets, `<dl class=props>`, on one line: `{ URL → _url_ ⁏ step → 0 }`. What an item is can have
/// commas of its own.
fn props(list: &Element) -> Text {
    let mut items: Vec<Text> = Vec::new();
    for node in &list.children {
        let Node::Element(part) = node else { continue };
        match part.name.as_str() {
            "dt" => items.push(Text::of(&[&prose(&part.children), &" →"])),
            "dd" => {
                let value = step(&part.children).text;
                match items.last_mut() {
                    Some(item) => *item = Text::of(&[&*item, &" ", &value]),
                    None => items.push(value),
                }
            }
            _ => {}
        }
    }
    Text::of(&[&"{ ", &Text::join(&items, " ⁏ "), &" }"]).into_published()
}

/// The points of a list without an order: `• a`.
fn points(list: &Element) -> Vec<Text> {
    steps(list).into_iter().map(|item| Text::of(&[&"• ", &item.text]).into_published()).collect()
}

/// A step from its line, which can hold steps of its own: `For each x of xs: do y.`
pub fn one_line(text: &Text) -> Step {
    let text = &plain_end(text);
    match split_inline(text) {
        Some((head, rest)) => Step { label: None, text: head, body: vec![one_line(&rest)] },
        None => Step { label: None, text: text.clone(), body: vec![] },
    }
}

/// A line as the WHATWG's texts end one. Others leave the full stop out, write two colons, and say that steps follow where a colon does:
/// “If _x_ is null, then run the following substeps:” is “If _x_ is null, then:”.
fn plain_end(text: &Text) -> Text {
    let mut text = text.clone().trimmed();
    // “let _x_ be 1”: some texts write no capital letter. A value, “the empty string”, stays.
    const VERBS: &[&str] = &[
        "let",
        "if",
        "set",
        "for",
        "return",
        "while",
        "throw",
        "queue",
        "append",
        "resolve",
        "reject",
        "remove",
        "perform",
        "run",
        "otherwise,",
        "otherwise",
        "else",
        "add",
        "parse",
        "dispatch",
        "attach",
        "convert",
        "wait",
        "abort",
        "fire",
        "update",
        "initialize",
        "assert:",
        "increment",
        "decrement",
        "create",
        "invoke",
        "execute",
        "call",
        "continue",
        "increase",
        "decrease",
        "insert",
        "enqueue",
        "issue",
        "do",
        "reflect",
        "collect",
        "request",
    ];
    if text.split(' ').next().is_some_and(|word| VERBS.contains(&word)) {
        text = text.capital();
    }
    // “Let _x_ be a new _y_, with { a → 1 }”: the items were a list, which ends without a full stop.
    if text.ends_with(" }") && text.contains(" → ") {
        return Text::of(&[&text, &"."]);
    }
    while text.ends_with("::") || text.ends_with(".:") || text.ends_with(",:") {
        let end = text.len() - 2;
        text = Text::of(&[&text.slice(0, end), &":"]);
    }
    if let Some(head) = text.strip_suffix(':')
        && let Some(end) = where_steps_follow(head)
    {
        // “Otherwise, run these steps:”, and “If _x_, then run these steps:”.
        let head = text.slice(0, end);
        let head = head.strip_suffix(',').map_or(head.clone(), |rest| head.slice(0, rest.len()));
        // Those words can be a paragraph of their own, behind the points of the condition. The line is made of it all the same.
        return Text::of(&[&head, &":", &text.slice(end, text.len()).nothing()]);
    }
    let closes =
        |c: char| matches!(c, '.' | ':' | ';' | ',' | '!' | '?' | '|' | '‖') || cases::GOES_ON.contains(c);
    // A step that says something, and not a value, an item or what a list goes on with: “_changedList_”, “`c` is null; or”.
    let first = text.split([' ', ',']).next().unwrap_or("");
    let says = first.len() > 1
        && first.starts_with(|c: char| c.is_ascii_uppercase())
        && first.chars().all(|c| c.is_ascii_alphabetic());
    let goes_on = [" and", " or", " then", ".)", " |"].iter().any(|end| text.ends_with(end))
        || text.ends_with(')') && text.len() < 40;
    if says && !text.ends_with(closes) && !goes_on && !text.contains(" ⁏ ") {
        text = Text::of(&[&text, &"."]);
    }
    text
}

/// Where the words of a line end that says at its end that steps follow: “…, then perform the following sub-steps”.
fn where_steps_follow(head: &str) -> Option<usize> {
    const VERBS: &[&str] = &["run ", "perform ", "execute ", "do ", "follow ", "carry out "];
    const WHICH: &[&str] = &[
        "the following ",
        "these ",
        "this ",
        "following ",
        "the ",
        "the below ",
        "the associated ",
        "the remaining following ",
    ];
    const STEPS: &[&str] = &[
        "steps",
        "step",
        "substeps",
        "sub-steps",
        "sub steps",
        "substep",
        "steps instead",
        "substeps instead",
        "steps below",
        "steps synchronously",
        "actions",
        "action",
        "checks",
        "algorithm",
        "",
    ];
    if !(head.starts_with("If ")
        || head.starts_with("Otherwise")
        || head.starts_with("For each ")
        || head.starts_with("While ")
        || head.starts_with("Else"))
    {
        return None;
    }
    VERBS.iter().find_map(|verb| {
        let at = head.rfind(verb).filter(|at| head[..*at].ends_with([' ', ',']))?;
        let rest = &head[at + verb.len()..];
        let is_it = WHICH.iter().any(|which| {
            rest.strip_prefix(which).is_some_and(|rest| STEPS.contains(&rest))
                || rest == which.trim_end() && *which == "the following "
        });
        let before = head[..at].trim_end();
        let before = before
            .strip_suffix(" then")
            .or_else(|| before.strip_suffix(",then"))
            .unwrap_or(before)
            .trim_end();
        // Only after a comma: “If the user wants to run these steps:” is about them.
        (is_it && before.ends_with(',') || is_it && head[..at].ends_with(" then ")).then_some(before.len())
    })
}

/// The rows of a table whose cells have steps, each cell with its words and what is under them.
fn cells(table: &Element) -> Vec<Vec<Step>> {
    let mut out = Vec::new();
    for node in &table.children {
        let Node::Element(part) = node else { continue };
        if part.name != "tr" {
            out.extend(cells(part));
            continue;
        }
        let cell = |node: &Node| match node {
            Node::Element(cell) => Some(match item_steps(&cell.children).as_slice() {
                [one] => one.clone(),
                steps => Step { label: None, text: Text::default(), body: steps.to_vec() },
            }),
            Node::Text(_) => None,
        };
        out.push(part.children.iter().filter_map(cell).collect());
    }
    out
}

/// What stands between the cells of a row, and in front of the first and behind the last one.
pub const CELL: &str = "|";

/// The same in a row of headings.
pub const HEADING: &str = "‖";

/// A cell without words.
pub const EMPTY: &str = "∅";

/// A table that is a unit of its own: its caption, and all its rows, with those that only tell what the ones below are.
fn whole_table(table: &Element) -> Text {
    let mut lines = Vec::new();
    for node in &table.children {
        if let Node::Element(caption) = node
            && caption.name == "caption"
        {
            lines.push(prose(&caption.children));
        }
    }
    lines.extend(rows_of(table).into_iter().map(|(_, line)| line));
    Text::join(&lines, " ")
}

/// The rows of a table: `‖ Event type ‖ Legacy event type ‖`, `| animationend | webkitAnimationEnd |`. A cell that spans several rows or
/// columns is in each of them. A row whose only cell is a heading over all columns tells what the rows below are, and is left out.
fn rows(table: &Element) -> Vec<Text> {
    rows_of(table).into_iter().filter(|(is_title, _)| !is_title).map(|(_, line)| line).collect()
}

/// The rows, each with whether its only cell is a heading over all columns.
fn rows_of(table: &Element) -> Vec<(bool, Text)> {
    let line = |Row { is_heading, is_title, cells }: Row| {
        let mark = if is_heading { HEADING } else { CELL };
        (
            is_title,
            Text::of(&[&mark, &" ", &Text::join(&cells, &format!(" {mark} ")), &" ", &mark]).into_published(),
        )
    };
    cells_of(table).into_iter().map(line).collect()
}

/// The rows with their cells.
fn cells_of(table: &Element) -> Vec<Row> {
    fn all<'a>(element: &'a Element, out: &mut Vec<&'a Element>) {
        for node in &element.children {
            match node {
                Node::Element(part) if part.name == "tr" => out.push(part),
                Node::Element(part) => all(part, out),
                Node::Text(_) => {}
            }
        }
    }
    let mut found = Vec::new();
    all(table, &mut found);
    let span =
        |cell: &Element, name: &str| cell.attribute(name).trim().parse::<usize>().unwrap_or(1).clamp(1, 1000);
    // What a cell says is a value, which ends without a full stop.
    let has_blocks = |cell: &Element| {
        cell.children.iter().any(|node| matches!(node, Node::Element(inner) if is_block(inner)))
    };
    // A list in a cell is part of what the cell says.
    let words = |cell: &Element| {
        let text = if has_blocks(cell) { all_said(&cell.children) } else { prose(&cell.children) };
        if text.is_empty() { EMPTY.into() } else { text }
    };
    // By column, the cells of rows above that go on, with the number of rows that they still are in.
    let mut above: Vec<(usize, Text)> = Vec::new();
    let mut out: Vec<(bool, bool, Vec<Text>)> = Vec::new();
    for row in found {
        let mut cells: Vec<Text> = Vec::new();
        let mut open: Vec<(usize, Text)> = Vec::new();
        let go_on = |cells: &mut Vec<Text>, open: &mut Vec<(usize, Text)>| {
            while let Some((more, text)) = above.get(cells.len()).filter(|(more, _)| *more > 0) {
                open.push((more - 1, text.clone()));
                cells.push(text.clone());
            }
        };
        let own: Vec<&Element> = row
            .children
            .iter()
            .filter_map(|node| if let Node::Element(cell) = node { Some(cell) } else { None })
            .collect();
        for cell in &own {
            go_on(&mut cells, &mut open);
            let text = words(cell);
            for _ in 0..span(cell, "colspan") {
                open.push((span(cell, "rowspan") - 1, text.clone()));
                cells.push(text.clone());
            }
        }
        go_on(&mut cells, &mut open);
        above = open;
        let is_heading = !own.is_empty() && own.iter().all(|cell| cell.name == "th");
        // One that goes on from the row above is a cell too: “‖ Element ‖ Example ‖”.
        let is_alone = matches!(own.as_slice(), [one] if span(one, "colspan") >= cells.len());
        out.push((is_heading, is_heading && is_alone && cells.len() > 1, cells));
    }
    let width = out.iter().map(|(.., cells)| cells.len()).max().unwrap_or(0);
    let row = |(is_heading, is_title, mut cells): (bool, bool, Vec<Text>)| {
        let is_title = is_title && cells.len() == width;
        if is_title {
            cells.truncate(1);
        }
        Row { is_heading, is_title, cells }
    };
    out.into_iter().filter(|(.., cells)| !cells.is_empty()).map(row).collect()
}

/// A list of cases (`<dl class=switch>`): a step for each, with what it does under it.
fn cases_of(list: &Element) -> Vec<Step> {
    let mut out: Vec<Step> = Vec::new();
    for node in &list.children {
        let Node::Element(part) = node else { continue };
        let case_said = || Text::of(&[&"↪ ", &prose(&part.children)]).into_published();
        match part.name.as_str() {
            // Several cases in a row share what follows them.
            "dt" => match out.last_mut() {
                Some(case) if case.body.is_empty() => case.text = Text::of(&[&case.text, &" ", &case_said()]),
                _ => out.push(Step { label: None, text: case_said(), body: vec![] }),
            },
            "dd" => {
                let Some(case) = out.last_mut() else { continue };
                let mut steps = steps_of_one(&part.children, true);
                with_its_mark(part, steps.first_mut());
                for step in steps {
                    match step.text.is_empty() {
                        true => case.body.extend(step.body),
                        false => case.body.push(step),
                    }
                }
            }
            _ => {}
        }
    }
    out
}

/// A definition: the element `<dfn>` with an id.
#[derive(Clone, Debug)]
pub struct Definition {
    pub id: String,
    /// The paragraph that it is in, where it is marked as a link to its own id with `DEFINES` in front.
    pub text: Text,
    /// The words that are defined.
    pub words: Text,
    /// `data-dfn-type`: `interface`, `dict-member`.
    pub kind: String,
    /// `data-dfn-for`: what it belongs to.
    pub of: String,
    /// How many steps it has.
    pub steps: usize,
    /// Whether its words are code: a member of an interface, an element.
    pub is_code: bool,
    /// Whether it is an item of a list that says what something consists of.
    pub is_item: bool,
    /// Whether it is one of the values that something can have, by the words in front of its list: “which is one of the following:” (HTML §4.8.11.1).
    pub is_value: bool,
    /// Whether it is in a heading: “⟦Data state⟧”.
    pub is_title: bool,
}

/// What stands in front of a list of the values that something can have.
fn lists_values(intro: &str) -> bool {
    let says = [
        "one of the following",
        "potential values",
        "possible values",
        "following values",
        "following states",
        "these values",
        "these states",
        "possible states",
        "one of these",
        "one of:",
        "of the states",
        "takes one of",
        "by switching on",
    ];
    says.iter().any(|words| intro.contains(words))
}

/// A standard's page and where its definitions are.
pub struct Standard {
    root: Element,
    /// The path of each element with an id: the places of its ancestors among their siblings.
    ids: BTreeMap<String, Vec<usize>>,
    /// The words that got lost when the steps of each timeline were put in their places.
    gone: Vec<Piece>,
    listed: OnceLock<Vec<Listed>>,
    /// What it says outside its lists of steps.
    said: OnceLock<Vec<Other>>,
    forms: OnceLock<Forms>,
    /// How its headings are called.
    headings: OnceLock<HashSet<String>>,
}

/// Whether an id is one of those that Bikeshed counts for the links of a page: `d4417e3331`, `afe3eb662`.
fn is_of_a_link(id: &str) -> bool {
    let is_hash = id.len() >= 8 && id.chars().all(|c| matches!(c, '0'..='9' | 'a'..='f'));
    is_hash && id.chars().any(|c| c.is_ascii_digit()) && id.chars().any(|c| c.is_ascii_alphabetic())
}

/// A list of steps with what an entry has as its id to be about it.
#[derive(Clone, Debug)]
pub struct Listed {
    /// The id of its definition, or `section/3` when no id names it: the third list under that heading.
    pub id: String,
    /// The id of the heading of the second or third level that it is under.
    pub section: String,
    /// The words of the nearest heading, and its id.
    pub title: String,
    pub heading: String,
    /// The ids of all the headings that it is under, the outer ones first.
    pub under: Vec<String>,
    pub algorithm: Algorithm,
    /// The file that it is in.
    pub page: String,
    /// Why it is none of the text's algorithms, when nothing that is to be done calls it: the text says that its section is
    /// informative, for instance.
    pub aside: Option<&'static str>,
}

/// What a text says outside its lists of steps.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OtherKind {
    Paragraph,
    Table,
    /// A property or a descriptor of CSS, or what HTML says of an element: a table with fixed rows.
    Property,
    Idl,
    /// A block of a grammar: CDDL, ABNF.
    Production,
    /// A style sheet, such as that of the user agent (HTML §15.3).
    Css,
    /// Another block of code.
    Code,
}

/// A part of a text outside its lists of steps.
#[derive(Clone, Debug)]
pub struct Other {
    pub kind: OtherKind,
    /// The id of the heading that it is under.
    pub heading: String,
    pub under: Vec<String>,
    pub text: Text,
    /// The ids of the definitions in it.
    pub ids: Vec<String>,
    /// The file that it is in.
    pub page: String,
    /// Why nothing in it is to be done, when the text says so.
    pub aside: Option<&'static str>,
    /// Why it says nothing by itself: it is a term in front of its description, or the title of a section, and what it names is said behind it. What has a meaning or an entry
    /// of its own is what it is all the same.
    pub introduces: Option<&'static str>,
    /// What it is called when it is a paragraph that defines nothing: `section/prose-3` is the third under that heading in which no word asks for
    /// something, and `section/requirement-3` the third in which one does. None for what introduces a list of steps.
    pub name: Option<String>,
    /// The points behind it, each after a `•`, when it ends in a colon and a list without an order follows.
    pub points: Text,
    /// Which of the page's paragraphs has it among its points.
    pub point_of: Option<usize>,
    /// The definitions in the terms that it describes, when it is the first paragraph of a description: “⟦mode⟧ | A string, initially *"a"*.”
    pub terms: Vec<String>,
    /// The paragraph in front of the list of terms that it is in: “A `URL` object has an associated:”.
    pub before: Option<usize>,
    /// The rows of a table.
    pub rows: Vec<Row>,
}

/// A row of a table, with the words of each cell. A cell that spans several rows or columns is in each of them.
#[derive(Clone, Debug)]
pub struct Row {
    pub is_heading: bool,
    /// Whether it is one heading over all columns, and has only that one.
    pub is_title: bool,
    pub cells: Vec<Text>,
}

impl Other {
    /// The paragraph with the points behind it.
    pub fn with_points(&self) -> Text {
        match self.points.is_empty() {
            true => self.text.clone(),
            false => Text::of(&[&self.text, &" ", &self.points]),
        }
    }
}

/// Whether an element is around the text and none of it: its table of contents, its index, its title page.
pub(crate) fn is_around(element: &Element) -> bool {
    matches!(element.name.as_str(), "nav" | "head" | "script" | "style" | "template")
        || [
            "toc",
            "index",
            "head",
            "dfn-panel",
            "dfn-panel-refs",
            "copyright",
            "footnotes-sep",
            "removeOnSave",
            "amendment-toggles",
        ]
        .iter()
        .any(|class| element.has_class(class))
}

/// Whether an element shows how something is used, for the reader.
pub(crate) fn is_example(element: &Element) -> bool {
    ["example", "illegal", "bad", "extract", "css-example", "markup-example", "note", "wpt-tests-block"]
        .iter()
        .any(|class| element.has_class(class))
}

/// Why a block of code is not to be done.
pub const SHOWN: &str = "it is code for the reader";

/// Whether a block of code only shows how something is used: its own class says so or that of the box around it, or the sentence in front of it, or a heading above it; or it is a whole document. Any other block
/// says something of its own, as a grammar, a formula or a style sheet that every browser has, in whatever language: CSS Color has its conversions in JavaScript. Who finds one that only shows something marks it
/// `reader`.
fn is_shown(
    block: &Element,
    around: &Element,
    front: &str,
    headings: &[(u8, String, String, Option<&'static str>)],
) -> bool {
    const CLASSES: &[&str] = &["illegal", "bad", "extract", "output"];
    const WORDS: &[&str] = &["example", "for instance", "illustrat", "consider ", "suppose ", "imagine "];
    const DOCUMENTS: &[&str] = &["<?xml", "<!doctype html", "<html"];
    let front = front.to_lowercase();
    let front = front.trim_end_matches(['.', ':', ' ']);
    let sentence = front.rsplit(". ").next().unwrap_or_default();
    let says = words_of(&block.children).to_lowercase();
    // “Example.” with a whole paragraph behind it (Unicode Standard §3.12.2)
    let begins = [front, says.as_str()].iter().any(|words| words.starts_with("example"));
    block.attribute("class").contains("example")
        || around.attribute("class").contains("example")
        || CLASSES.iter().any(|class| block.has_class(class))
        || begins
        || WORDS.iter().any(|word| sentence.contains(word))
        || ["such as", "like this"].iter().any(|end| sentence.ends_with(end))
        || headings.iter().any(|(level, id, title, _)| {
            *level > 1 && [id, title].iter().any(|words| words.to_lowercase().contains("example"))
        })
        || DOCUMENTS.iter().any(|begin| says.trim_start_matches(['`', ' ']).starts_with(begin))
}

/// Whether an element is a part of a line. One that holds a block is none.
fn is_inline(element: &Element) -> bool {
    const INLINE: &[&str] = &[
        "a",
        "abbr",
        "acronym",
        "b",
        "bdi",
        "bdo",
        "big",
        "br",
        "c-",
        "cite",
        "code",
        "data",
        "del",
        "dfn",
        "em",
        "emu-const",
        "emu-nt",
        "emu-t",
        "emu-val",
        "font",
        "i",
        "img",
        "ins",
        "kbd",
        "label",
        "mark",
        "math",
        "object",
        "q",
        "rb",
        "rp",
        "rt",
        "ruby",
        "s",
        "samp",
        "small",
        "span",
        "strike",
        "strong",
        "sub",
        "sup",
        "svg",
        "time",
        "tt",
        "u",
        "var",
        "wbr",
    ];
    let is_part = |node: &Node| matches!(node, Node::Element(child) if !is_inline(child));
    INLINE.contains(&element.name.as_str())
        && (matches!(element.name.as_str(), "svg" | "math" | "object")
            || !element.children.iter().any(is_part))
}

/// Whether a block, or the `<code>` in it, has one of these classes: what it is written in.
fn has_code_of(block: &Element, names: &[&str]) -> bool {
    let is_one = |element: &Element| names.iter().any(|name| element.has_class(name));
    is_one(block)
        || block
            .children
            .iter()
            .any(|node| matches!(node, Node::Element(inner) if inner.name == "code" && is_one(inner)))
}

/// The ids of the definitions in an element, without those for the reader only.
fn dfn_ids(element: &Element) -> Vec<String> {
    definitions_in(element, &element.children)
}

/// The ids of the definitions in some parts of an element. One without an id has the element's.
fn definitions_in<'a>(element: &Element, nodes: impl IntoIterator<Item = &'a Node>) -> Vec<String> {
    let mut out = Vec::new();
    for node in nodes {
        let Node::Element(child) = node else { continue };
        if aside(child) || is_example(child) {
            continue;
        }
        if child.name == "dfn" {
            out.extend(own_ids(child).into_iter().chain(ids_in(child)).chain(own_ids(element)).next());
        } else {
            out.extend(dfn_ids(child));
        }
    }
    out
}

/// Whether the definition of a text with this id only names what another text defines: all of its words are a link there, as in HTML's list of what it
/// takes from others.
pub fn is_defined_elsewhere(text: &Text, id: &str) -> bool {
    let own = format!("{DEFINES}{id}");
    let is_elsewhere = |target: &str| !target.starts_with(['#', '=']);
    // `` `both` ``: the marks of code can be outside of the link.
    let words = |link: &Link| text[link.start..link.end].trim_matches('`').len();
    text.links().iter().filter(|link| link.target == own).any(|own| {
        let is_all =
            |link: &&Link| link.start >= own.start && link.end <= own.end && words(link) == words(own);
        text.links().iter().filter(is_all).any(|link| is_elsewhere(&link.target))
    })
}

/// Whether a text says something: `'*' | '/'` does, and the marks between blocks do not.
fn says_something(text: &str) -> bool {
    text.chars().any(|c| !c.is_whitespace() && !",.;:?!…↑()[]{}\"=–—-".contains(c))
}

/// Add what stands under the last heading, when it has any words.
fn add_other(kind: OtherKind, text: Text, ids: Vec<String>, found: &Found, out: &mut Vec<Other>) {
    if !says_something(&text) {
        return;
    }
    let heading = found.headings.last().map_or_else(|| "start".to_string(), |(_, id, ..)| id.clone());
    // “This section is informative”, and what it declares browsers have all the same: `initUIEvent()` (UI Events §6.1), and `getUserMedia()` of `navigator` (Media Capture §10.3).
    let aside = found.why_here().filter(|why| !(kind == OtherKind::Idl && *why == INFORMATIVE));
    let under = found.headings.iter().map(|(_, id, ..)| id.clone()).collect();
    let page = found.page.clone();
    let introduces = found.introduces;
    let (name, points, point_of, terms, before) = (None, Text::default(), None, vec![], None);
    let rows = vec![];
    out.push(Other {
        kind,
        heading,
        under,
        text,
        ids,
        page,
        aside,
        introduces,
        name,
        points,
        point_of,
        terms,
        before,
        rows,
    });
}

/// The words of a heading without its number.
fn title_of(heading: &Element) -> String {
    prose_of(heading.children.iter().filter(|node| !is_number(node))).to_string()
}

/// What a heading is called: its id, which can be on the element around it, or the name that `name_headings` gave it. An id that is a whole phrase gives way to that name. One that is some words with
/// spaces between them, as HTML allows none, has `_` in their place: the name is one word of `marks.txt`, and another one than that of a definition in the heading, whose id has `-` there.
fn id_of_heading(heading: &Element, around: &Element) -> String {
    let id = own_ids(heading)
        .into_iter()
        .chain(own_ids(around))
        .next()
        .filter(|_| heading.attribute(FOR_A_PHRASE).is_empty());
    id.unwrap_or_else(|| heading.attribute(NAME).to_string()).replace(' ', "_")
}

/// The attribute with the name of a heading without an id.
const NAME: &str = "#name";

/// The attribute of a heading whose id is a whole phrase, in a text whose headings are called by their anchors.
const FOR_A_PHRASE: &str = "#phrase";

/// Whether an id is so many words of a text that `cargo xtask words` would take it for a sentence of it: six.
fn is_a_phrase(id: &str) -> bool {
    id.split(['-', '_']).filter(|word| !word.is_empty()).count() >= 6
}

/// Name the headings that have no id: by the number that they begin with. In a text that numbers them so, one without a number is called by its place among all
/// headings, because the words of some such texts may not be in the repository; in any other, by its words. Where only a few have a number, as in UTS #35, a
/// heading is called by its anchor, `<a name=Hats>`, which is how others name it, and by its number or its place when it has none; one with an id is, too, when
/// that is a whole phrase.
fn name_headings(root: &mut Element) {
    fn go(element: &mut Element, name: &mut impl FnMut(&mut Element)) {
        for node in &mut element.children {
            let Node::Element(child) = node else { continue };
            if is_heading(child) { name(child) } else { go(child, name) }
        }
    }
    let (mut all, mut with_number) = (0, 0);
    go(root, &mut |heading| {
        if heading.attribute("id").is_empty() {
            all += 1;
            with_number += usize::from(number_in_words(&title_of(heading)).is_some());
        }
    });
    let has_numbers = with_number > 0;
    let are_few = has_numbers && with_number * 10 < all;
    let mut seen = 0;
    go(root, &mut |heading| {
        seen += 1;
        let title = title_of(heading);
        let name = match (anchor_in(heading).filter(|_| are_few), number_in_words(&title)) {
            (Some(anchor), _) => anchor,
            (None, Some(number)) => number,
            (None, None) if has_numbers => format!("heading-{seen}"),
            (None, None) => title.to_lowercase().replace(' ', "-"),
        };
        heading.attributes.push((NAME.to_string(), name));
        if are_few && is_a_phrase(heading.attribute("id")) {
            heading.attributes.push((FOR_A_PHRASE.to_string(), "true".to_string()));
        }
    });
}

/// The names that the headings of a page have which say no id: how its units call them, so that what names a section of it can, too.
pub fn names_of_headings(text: &str) -> Result<BTreeSet<String>> {
    fn go(element: &Element, names: &mut BTreeSet<String>) {
        names.extend(Some(element.attribute(NAME).to_string()).filter(|name| !name.is_empty()));
        for node in &element.children {
            if let Node::Element(child) = node {
                go(child, names);
            }
        }
    }
    let (mut root, mut names) = (page(text)?, BTreeSet::new());
    name_headings(&mut root);
    go(&root, &mut names);
    Ok(names)
}

/// The last anchor of the old kind in an element: one that was there before stands in front of the one with the words.
fn anchor_in(element: &Element) -> Option<String> {
    let children = element.children.iter().rev().filter_map(|node| match node {
        Node::Element(child) => Some(child),
        Node::Text(_) => None,
    });
    let own = |child: &Element| {
        let name = child.attribute("name");
        (child.name == "a" && !name.is_empty()).then(|| name.to_string())
    };
    children.into_iter().find_map(|child| own(child).or_else(|| anchor_in(child)))
}

/// The number that the words of a heading begin with: `1.1.1` of “1.1.1 Hats”, `a.1` of “A.1 Hats” and `appendix-a` of “Appendix A: Hats”.
fn number_in_words(title: &str) -> Option<String> {
    let mut words = title.split(' ');
    let first = words.next()?.trim_end_matches(['.', ':']).to_lowercase();
    let is_number = |part: &str| !part.is_empty() && part.bytes().all(|b| b.is_ascii_digit());
    let is_letter = |part: &str| part.len() == 1 && part.bytes().all(|b| b.is_ascii_lowercase());
    if matches!(first.as_str(), "appendix" | "annex" | "chapter") {
        let own = words.next()?.trim_end_matches(['.', ':']).to_lowercase();
        return (is_number(&own) || is_letter(&own)).then(|| format!("{first}-{own}"));
    }
    let mut parts = first.split('.');
    let begins = parts.next()?;
    let more: Vec<&str> = parts.collect();
    let has_number = is_number(begins) || is_letter(begins) && !more.is_empty();
    (has_number && more.iter().all(|part| is_number(part))).then_some(first.clone())
}

/// Some words of a page that nothing of what is read of it has.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lost {
    /// The id of the heading that they are under.
    pub heading: String,
    /// The file that they are in.
    pub page: String,
    pub words: String,
}

/// What `lists` found so far.
struct Found {
    out: Vec<Listed>,
    /// The headings that the place is under: the level, the id and the words of each, and why the section says nothing that is to be done.
    headings: Vec<(u8, String, String, Option<&'static str>)>,
    counts: BTreeMap<String, usize>,
    ids: BTreeSet<String>,
    /// The definition in the term before the description that the place is in, with the words of the term, until a list is about it.
    defined: Option<(String, Text)>,
    /// The words of the paragraph in front of a box without a name, and what it defines, until a list in the box is about it.
    before_the_box: Option<(Text, Vec<String>)>,
    /// Whether the place is in a warning, an open question or a figure: a list there is none of the text's steps.
    in_a_remark: bool,
    /// Why nothing in the block around the place is to be done, where the text says so of a block and not of its section (`why_apart`).
    within: Option<&'static str>,
    /// Why the words around the place say nothing by themselves.
    introduces: Option<&'static str>,
    /// Whether what stands right under the last heading is informative, and the sections in it are not.
    without_sections: bool,
    /// The file of the page.
    page: String,
}

/// An algorithm among several that one list of steps is for.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Shared {
    id: String,
    /// The interface that has it, when it is a member.
    of: String,
    /// The words of its definition.
    words: Text,
}

/// The algorithms that the introduction of a list names: the members that it is about, “The ⟦`DOMPointReadOnly`(_x_)⟧ and ⟦`DOMPoint`(_x_)⟧
/// constructors, when invoked, must run the following steps:”, and what it says to do, “To ⟦create a `DOMPointReadOnly` from the
/// dictionary⟧, or to ⟦create a `DOMPoint` from the dictionary⟧, follow these steps:”. The overloads of one member are one.
fn algorithms_of(paragraph: &Element) -> Vec<Shared> {
    fn go(element: &Element, before: &mut String, out: &mut Vec<Shared>) {
        for node in &element.children {
            let child = match node {
                Node::Text(text) => {
                    before.push_str(text);
                    continue;
                }
                Node::Element(child)
                    if aside(child) || matches!(child.name.as_str(), "ol" | "ul" | "dl" | "table") =>
                {
                    continue;
                }
                Node::Element(child) => child,
            };
            if child.name != "dfn" {
                go(child, before, out);
                continue;
            }
            let words = prose(&child.children);
            let kind = child.attribute("data-dfn-type");
            let is_member = matches!(kind, "method" | "attribute" | "constructor")
                || kind.is_empty() && words.starts_with('`');
            let is_done =
                before.split_whitespace().next_back().is_some_and(|word| word.eq_ignore_ascii_case("to"));
            let id = own_ids(child).into_iter().chain(ids_in(child)).next();
            if let Some(id) = id.filter(|_| is_member || is_done) {
                let name = |words: &Text| words.split('(').next().unwrap_or("").to_string();
                let of = child.attribute("data-dfn-for").to_string();
                if is_done || !out.iter().any(|one| one.of == of && name(&one.words) == name(&words)) {
                    out.push(Shared { id, of, words: words.clone() });
                }
            }
            before.push_str(&words);
        }
    }
    let mut out = Vec::new();
    go(paragraph, &mut String::new(), &mut out);
    out
}

/// “a new `DOMPointReadOnly` or `DOMPoint` object as appropriate” (Geometry §2): for `DOMPoint`'s constructor and for what creates a `DOMPoint`,
/// that is a new `DOMPoint` object.
fn appropriate(step: &mut Step, one: &Shared) {
    const SAID: &str = " as appropriate";
    let is_code = |c: char| c.is_ascii_alphanumeric();
    let mut from = 0;
    while let Some(at) = step.text[from..].find(SAID).map(|at| from + at) {
        from = at + SAID.len();
        // The two names in front of it: ``…`A` or `B``` and maybe a word: “object”.
        let Some(middle) = step.text[..at].rfind("` or `") else { continue };
        let end = middle + "` or `".len() + step.text[middle + "` or `".len()..].find('`').unwrap_or(0);
        let Some(start) = step.text[..middle].rfind('`') else { continue };
        let names = [&step.text[start + 1..middle], &step.text[middle + "` or `".len()..end]];
        let is_plain = names.iter().all(|name| !name.is_empty() && name.chars().all(is_code))
            && !step.text[end + 1..at].contains(['.', ',', ':']);
        let is_this = |name: &str| {
            one.of == name
                || one.words.contains(&format!("`{name}`"))
                || one.words.starts_with(&format!("`{name}"))
        };
        let which: Vec<usize> = (0..2).filter(|&i| is_this(names[i]) && !(one.of == names[1 - i])).collect();
        // `DOMPointReadOnly` starts with `DOMPoint`: the longer one is meant.
        let which = match which[..] {
            [i] => i,
            [_, _] => usize::from(names[1].len() > names[0].len()),
            _ => continue,
        };
        if !is_plain {
            continue;
        }
        let kept = if which == 0 { (start, middle + 1) } else { (middle + "` or ".len(), end + 1) };
        let text = &step.text;
        step.text = Text::of(&[
            &text.slice(0, start),
            &text.slice(kept.0, kept.1),
            &text.slice(end + 1, at),
            &text.piece(&text[at + SAID.len()..]),
        ]);
        from = 0;
    }
    step.body.iter_mut().for_each(|inner| appropriate(inner, one));
}

/// “For ⟦`fillText()`⟧, this's fill style must be applied to the shapes …. For ⟦`strokeText()`⟧, the reverse holds: …” (HTML §4.12.5.1.10), in
/// a list that both methods share: each has the sentence that is for it, and not that for the other.
fn for_others(step: &mut Step, one: &Shared, all: &[Shared]) {
    let start = |one: &Shared| {
        let name = one.words.trim_start_matches('`').split(['(', '`']).next().unwrap_or_default();
        format!("For `{name}()`, ")
    };
    if step.text.contains(&start(one)) {
        for other in all.iter().filter(|other| other.id != one.id && start(other) != start(one)) {
            if let Some(from) = step.text.find(&start(other)) {
                let end = cases::end_of_sentence(&step.text, from);
                let (before, after) = (step.text.slice(0, from), step.text.slice(end, step.text.len()));
                step.text = Text::of(&[&before, &after]).trimmed();
            }
        }
    }
    step.body.iter_mut().for_each(|inner| for_others(inner, one, all));
}

/// Takes the steps out of a list that are other algorithms: the Geometry Interfaces Module has “Their deserialization steps, given
/// _serialized_ and _value_, are:” (Web IDL §2.8.3) with its list behind the last of the serialization steps, inside of their list.
fn other_algorithms(steps: &mut Vec<Step>) -> Vec<Step> {
    let is_other = |step: &Step| {
        let starts = ["Their ", "Its "].iter().any(|start| step.text.starts_with(start));
        starts
            && !step.body.is_empty()
            && step.text.contains(" steps")
            && [", are:", " are:", " are as follows:"].iter().any(|end| step.text.ends_with(end))
    };
    let (others, own) = std::mem::take(steps).into_iter().partition(is_other);
    *steps = own;
    others
}

/// What the paragraph in front of a box says and defines, where the box has no name and begins with a list: `<p>Whenever an object is to be
/// <dfn>attached</dfn>, the following steps are run:</p> <div class="ready-for-wider-review"> <dl class="switch">`. The box is only drawn
/// around the list, which belongs to the paragraph.
fn in_front_of_a_box(before: &[Node], element: &Element) -> Option<(Text, Vec<String>)> {
    list_in_a_box(element)?;
    let paragraph = before.iter().rev().find_map(|node| match node {
        Node::Element(e) if !aside(e) => Some(e),
        _ => None,
    })?;
    if paragraph.name != "p" || !prose(&paragraph.children).trim_end().ends_with(':') {
        return None;
    }
    Some((step(&paragraph.children).text, ids_in(paragraph)))
}

/// The place of the list that a box without a name begins with.
fn list_in_a_box(element: &Element) -> Option<usize> {
    if element.name != "div" || !own_ids(element).is_empty() || element.has_class("algorithm") {
        return None;
    }
    let is_nothing = |node: &Node| matches!(node, Node::Text(text) if text.trim().is_empty());
    let place = element.children.iter().position(|node| !is_nothing(node))?;
    let is_list = |list: &Element| list.name == "ol" || list.name == "dl" && list.has_class("switch");
    matches!(&element.children[place], Node::Element(list) if is_list(list)).then_some(place)
}

/// The member of an interface that the terms before a description define, and the words of the term. What a list under another term does,
/// “↪ _host state_”, is not what the term is.
fn defined_by(before: &[Node]) -> Option<(String, Text)> {
    let terms = before.iter().rev().map_while(|node| match node {
        Node::Element(e) if e.name == "dt" => Some(Some(e)),
        Node::Element(e) if e.name == "dd" => None,
        _ => Some(None),
    });
    let mut terms: Vec<&Element> = terms.flatten().collect();
    terms.reverse();
    terms
        .into_iter()
        .find_map(|term| members_in(term).into_iter().next().map(|id| (id, prose(&term.children))))
}

/// The ids of the members of interfaces that an element defines.
fn members_in(element: &Element) -> Vec<String> {
    let of_member = |id: &String| id.starts_with("dom-") || id.contains("-dom-") || id.contains("stringif");
    dfn_ids(element).into_iter().filter(of_member).collect()
}

impl Found {
    /// The pages after the first are the last children of its root.
    fn turn(&mut self, element: &Element) {
        let page = element.attribute(PAGE);
        if !page.is_empty() {
            self.page = page.to_string();
        }
    }

    /// Go on under a heading, in the element around it.
    fn enter(&mut self, heading: &Element, around: &Element) {
        let level = heading.name.as_bytes()[1] - b'0';
        self.headings.retain(|(known, ..)| *known < level);
        let title = title_of(heading);
        let is_informative = [around, heading].into_iter().find_map(why_apart);
        // The title of the whole text has everything under it.
        let why = is_about_the_text(&title).or(is_informative).filter(|_| level > 1);
        self.headings.push((level, id_of_heading(heading, around), title, why));
        self.without_sections = false;
    }

    /// The section says that it is informative.
    fn is_informative(&mut self, about: About) {
        match about {
            About::Section => {
                self.headings.iter_mut().rev().take(1).for_each(|(.., why)| *why = Some(INFORMATIVE))
            }
            About::WithoutSections => self.without_sections = true,
            About::Above | About::Itself => {}
        }
    }

    /// The rest of a section counts again: “This section is informative”, and behind some paragraphs “This section is normative” (SMIL Animation §3.6.4).
    fn is_normative(&mut self) {
        self.without_sections = false;
        if let Some((.., why)) = self.headings.last_mut()
            && *why == Some(INFORMATIVE)
        {
            *why = None;
        }
    }

    /// Why nothing that stands at the place is to be done.
    fn why_here(&self) -> Option<&'static str> {
        let of_a_section = self.headings.iter().find_map(|(.., why)| *why);
        of_a_section.or(self.without_sections.then_some(INFORMATIVE)).or(self.within)
    }

    /// The section of the second or third level, and the words of the nearest heading.
    fn section(&self) -> (String, String) {
        let title = self.headings.last().map_or("The start", |(_, _, title, _)| title.as_str());
        let of = self.headings.iter().rfind(|(level, ..)| *level <= 3).or(self.headings.first());
        (of.map_or_else(|| "start".to_string(), |(_, id, ..)| id.clone()), title.to_string())
    }
}

impl Standard {
    pub fn parse(text: &str) -> Result<Standard> {
        Ok(Standard::of(page(text)?))
    }

    /// The text that is in a page, or in several under one root.
    pub fn of(mut root: Element) -> Standard {
        fn number(element: &mut Element, next: &mut usize) {
            for node in &mut element.children {
                match node {
                    Node::Text(piece) => {
                        *next += 1;
                        piece.number = *next;
                    }
                    Node::Element(child) => number(child, next),
                }
            }
        }
        number(&mut root, &mut 0);
        let gone = crate::timelines::of_page(&mut root);
        crate::paragraphs::of_page(&mut root);
        name_headings(&mut root);
        let mut ids = BTreeMap::new();
        let mut open = vec![(&root, Vec::new())];
        while let Some((element, path)) = open.pop() {
            let id = element.attribute("id");
            if !id.is_empty() {
                // An id is on a definition or a heading; a reference to it can carry one of its own.
                ids.entry(id.to_string()).or_insert_with(|| path.clone());
            }
            for (i, child) in element.children.iter().enumerate() {
                if let Node::Element(child) = child {
                    let mut path = path.clone();
                    path.push(i);
                    open.push((child, path));
                }
            }
        }
        Standard {
            root,
            ids,
            gone,
            listed: OnceLock::new(),
            said: OnceLock::new(),
            forms: OnceLock::new(),
            headings: OnceLock::new(),
        }
    }

    /// Its IDL, by block.
    pub fn idl(&self) -> Vec<String> {
        crate::idl::blocks(&self.root)
    }

    /// Whether the page has an element with this id.
    pub fn has(&self, id: &str) -> bool {
        self.ids.contains_key(id)
    }

    /// Whether a heading is called so: by its id or, where it has none, by its number or its place.
    pub fn has_a_heading(&self, name: &str) -> bool {
        fn go(element: &Element, names: &mut HashSet<String>) {
            for node in &element.children {
                match node {
                    Node::Element(child) if is_heading(child) => {
                        names.insert(id_of_heading(child, element));
                    }
                    Node::Element(child) => go(child, names),
                    Node::Text(_) => {}
                }
            }
        }
        // Asked of every entry: a walk through all of HTML for each of them took a third of the time of whoever compared them.
        let names = self.headings.get_or_init(|| {
            let mut names = HashSet::new();
            go(&self.root, &mut names);
            names
        });
        names.contains(name)
    }

    /// Whether an id is that of a section, of a property or of an element: a link to it means that, and none of the sentences there. A section whose heading names an algorithm has its
    /// steps, and a heading with a definition in it is that one's.
    pub fn is_a_thing(&self, id: &str) -> bool {
        let Some(path) = self.ids.get(id) else { return false };
        let mut element = &self.root;
        for &place in path {
            let Node::Element(child) = &element.children[place] else { return false };
            element = child;
        }
        let is_a_section = is_heading(element) && dfn_ids(element).is_empty();
        if is_a_section {
            return !self.lists().iter().any(|listed| listed.id == id);
        }
        let of_css = ["property", "descriptor", "value", "type", "element", "element-attr", "attr-value"];
        element.name == "dfn" && of_css.contains(&element.attribute("data-dfn-type"))
    }

    /// The page itself.
    pub fn root(&self) -> &Element {
        &self.root
    }

    /// What it says in tables of a fixed form: its properties, attributes and elements.
    pub fn forms(&self) -> &Forms {
        self.forms.get_or_init(|| Forms::of(self))
    }

    /// The paragraph around the element with an id, its place in its parent, and the parent. `id+2` is
    /// the second paragraph after it: a definition's id is on its getter, and its setter comes next.
    fn around(&self, name: &str) -> Result<(&Element, usize, &Element)> {
        let (id, more) = match name.split_once('+') {
            Some((id, more)) => (id, more.parse().with_context(|| format!("`{name}`"))?),
            None => (name, 0),
        };
        let path = self.ids.get(id).with_context(|| format!("the standard has no id `{id}`"))?;
        let mut element = &self.root;
        let mut found = None;
        for &place in path {
            let Node::Element(child) = &element.children[place] else { bail!("`{id}` is not an element") };
            if is_block(child) || child.name == "td" {
                found = Some((child, place, element));
            }
            element = child;
        }
        let (mut paragraph, mut place, parent) =
            found.with_context(|| format!("`{id}` is in no paragraph"))?;
        let paragraphs = |e: &Element| e.name == "p" || e.name == "div" && is_algorithm(e);
        for left in (0..more).rev() {
            let next = parent.children.iter().enumerate().skip(place + 1).find_map(|(i, node)| match node {
                Node::Element(element) if paragraphs(element) && !aside(element) => Some((element, i)),
                _ => None,
            });
            match next {
                Some(next) => (paragraph, place) = next,
                // Where each algorithm is in a box of its own, the paragraphs go on in the next boxes.
                None => {
                    return self.after(path, parent, left).with_context(|| format!("no paragraph `{name}`"));
                }
            }
        }
        Ok((paragraph, place, parent))
    }

    /// The first paragraph after a box, or the one that is `more` behind it, with its place and what it is in.
    fn after(&self, path: &[usize], inside: &Element, more: usize) -> Option<(&Element, usize, &Element)> {
        fn paragraphs<'a>(
            element: &'a Element,
            from: usize,
            out: &mut Vec<(&'a Element, usize, &'a Element)>,
        ) {
            for (i, node) in element.children.iter().enumerate().skip(from) {
                let Node::Element(child) = node else { continue };
                match child.name.as_str() {
                    _ if aside(child) => {}
                    "p" => out.push((child, i, element)),
                    "div" | "section" => paragraphs(child, 0, out),
                    _ => {}
                }
            }
        }
        let mut element = &self.root;
        for &place in path {
            let Node::Element(child) = &element.children[place] else { return None };
            if std::ptr::eq(child, inside) {
                let mut found = Vec::new();
                paragraphs(element, place + 1, &mut found);
                return found.get(more).copied();
            }
            element = child;
        }
        None
    }

    /// Every list of steps that is in no other one, in order.
    pub fn lists(&self) -> &[Listed] {
        self.listed.get_or_init(|| {
            let mut found = Found {
                out: Vec::new(),
                headings: Vec::new(),
                counts: BTreeMap::new(),
                ids: BTreeSet::new(),
                defined: None,
                before_the_box: None,
                in_a_remark: false,
                within: None,
                introduces: None,
                without_sections: false,
                page: self.root.attribute(PAGE).to_string(),
            };
            self.lists_in(&self.root, &mut found);
            found.out
        })
    }

    fn lists_in(&self, element: &Element, found: &mut Found) {
        let around = found.within;
        found.within = around.or(why_apart(element));
        self.lists_of(element, found);
        found.within = around;
    }

    fn lists_of(&self, element: &Element, found: &mut Found) {
        let mut next = 0;
        for (i, node) in element.children.iter().enumerate() {
            let Node::Element(child) = node else { continue };
            found.turn(child);
            if child.name == "dd" {
                found.defined = defined_by(&element.children[..i]);
            }
            // The table of contents and the index are lists too.
            let is_around = child.name == "nav" || child.has_class("toc") || child.has_class("index");
            if i < next || aside(child) || is_around {
                continue;
            }
            if let Some(about) = informative(child, &element.children[..i]).filter(|_| found.within.is_none())
            {
                let heading = found.headings.last().map(|(_, id, ..)| id.clone());
                for listed in found
                    .out
                    .iter_mut()
                    .filter(|one| about == About::Above && Some(&one.heading) == heading.as_ref())
                {
                    listed.aside = listed.aside.or(Some(INFORMATIVE));
                }
                found.is_informative(about);
            }
            if says_that_it_is_normative(child) {
                found.is_normative();
            }
            if is_heading(child) {
                found.enter(child, element);
            }
            let is_switch = child.name == "dl" && child.has_class("switch");
            if child.name != "ol" && !is_switch {
                found.before_the_box = in_front_of_a_box(&element.children[..i], child);
                self.lists_in(child, found);
                found.before_the_box = None;
                // What the term says ends with its description.
                if child.name == "dd" {
                    found.defined = None;
                }
                continue;
            }
            let (steps, end) = match is_switch {
                true => (cases_of(child), i + 1),
                false => steps_of(&element.children, i),
            };
            let steps = if is_switch {
                let intro = element.children[..i].iter().rev().find_map(|node| match node {
                    Node::Element(e) if !aside(e) => Some(prose(&e.children)),
                    _ => None,
                });
                let around = || found.before_the_box.as_ref().map(|(words, _)| words.clone());
                with_labels(cases::switch(&intro.or_else(around).unwrap_or_default(), steps))
            } else {
                steps
            };
            next = end;
            let mut steps = steps;
            let behind = other_algorithms(&mut steps);
            if steps.is_empty() || !do_something(&steps) {
                continue;
            }
            // What introduces it: the paragraphs before it, the nearest first, up to another list.
            let before = element.children[..i].iter().rev().map_while(|node| match node {
                Node::Element(e) if e.name == "ol" && !aside(e) => None,
                node => Some(node),
            });
            let mut names = own_ids(child);
            let mut intro = None;
            // Words that are in no paragraph are one together: “The result of a _readable_ ⟦piped to⟧ a _writable_, given …” is about what it
            // defines first.
            let mut loose: Vec<Vec<String>> = Vec::new();
            let mut captions = Vec::new();
            for node in before {
                let Node::Element(e) = node else { continue };
                if e.name == "table" {
                    captions.extend(e.children.iter().filter_map(|node| match node {
                        Node::Element(caption) if caption.name == "caption" => {
                            own_ids(caption).into_iter().next()
                        }
                        _ => None,
                    }));
                }
                if !is_block(e) && !is_heading(e) {
                    loose.push(ids_in(e));
                    continue;
                }
                names.extend(loose.drain(..).rev().flatten());
                // A note, a warning or an open question between an algorithm and its steps is about none of the two.
                if aside(e) {
                    continue;
                }
                if intro.is_none() && !is_heading(e) {
                    intro = Some(step(&e.children).text);
                }
                names.extend(ids_in(e));
            }
            names.extend(loose.into_iter().rev().flatten());
            names.extend(own_ids(element));
            if intro.is_none()
                && let Some((words, ids)) = found.before_the_box.take()
            {
                intro = Some(words);
                names.extend(ids);
            }
            // `<dt><dfn id="dom-x-y">y()</dfn></dt> <dd>… <ol>`: the first list is about what the term before it defines, the next ones have
            // an introduction of their own.
            let defined = std::mem::take(&mut found.defined).filter(|(id, _)| !found.ids.contains(id));
            // Bikeshed gives each link an id: `ref-for-realm①`, `d4417e3331`. It says where the link is, not what the list is about. The id of a caption is that of
            // its table.
            names.retain(|id| !id.starts_with("ref-for-") && !is_of_a_link(id) && !captions.contains(id));
            // An id that is on another paragraph can reach it with a number of paragraphs.
            let more =
                names.iter().flat_map(|id| (1..=3).map(move |n| format!("{id}+{n}"))).collect::<Vec<_>>();
            let id = names
                .into_iter()
                .chain(more)
                .find(|id| !found.ids.contains(id) && self.as_written(id).is_ok_and(|a| a.steps == steps));
            let (section, title) = found.section();
            let deepest = found.headings.last().map_or_else(|| "start".to_string(), |(_, id, ..)| id.clone());
            // A section is informative with those in it.
            let aside = found.why_here().or(why_apart(child));
            // One without an id has the place that it has in its section.
            let count = found.counts.entry(deepest.clone()).or_default();
            *count += 1;
            // The first list of a section whose title names an algorithm: “§ 5.4 Strip URL for use in reports” (CSP §4.1.4).
            let titled = (*count == 1 && !found.ids.contains(&deepest))
                .then(|| deepest.clone())
                .filter(|id| self.as_written(id).is_ok_and(|a| a.steps == steps));
            let id = id.or(titled);
            let numbered = format!("{deepest}/{count}");
            let of_term = defined.filter(|_| id.is_none());
            let is_term = of_term.is_some();
            let (id, intro) = match of_term {
                Some((id, term)) => (Some(id), intro.filter(|text| !text.is_empty()).or(Some(term))),
                None => (id, intro),
            };
            let intro = match &id {
                Some(id) if !is_term => self.whole(id).map_or_else(|_| Text::default(), |a| a.intro),
                Some(_) => intro.unwrap_or_default(),
                None => intro.filter(|text| !text.is_empty()).unwrap_or_else(|| title.as_str().into()),
            };
            let id = id.unwrap_or(numbered);
            found.ids.insert(id.clone());
            let under: Vec<String> = found.headings.iter().map(|(_, id, ..)| id.clone()).collect();
            // The others that the same list is for.
            let shared = self.around(&id).map(|(paragraph, ..)| algorithms_of(paragraph)).unwrap_or_default();
            let is_shared = shared.len() > 1 && shared.iter().any(|one| one.id == id);
            let is_new = |other: &&Shared| is_shared && other.id != id && !found.ids.contains(&other.id);
            let others: Vec<String> = shared.iter().filter(is_new).map(|one| one.id.clone()).collect();
            let algorithm = Algorithm { intro, steps, after: vec![] };
            let algorithm = if is_shared { self.whole(&id).unwrap_or(algorithm) } else { algorithm };
            let listed = Listed {
                id,
                section,
                title,
                heading: deepest,
                under,
                algorithm,
                page: found.page.clone(),
                aside,
            };
            for other in others {
                if let Ok(algorithm) = self.whole(&other) {
                    found.ids.insert(other.clone());
                    found.out.push(Listed { id: other, algorithm, ..listed.clone() });
                }
            }
            for Step { text, body, .. } in behind {
                let count = found.counts.entry(listed.heading.clone()).or_default();
                *count += 1;
                let algorithm = Algorithm { intro: text, steps: body, after: vec![] };
                found.out.push(Listed {
                    id: format!("{}/{count}", listed.heading),
                    algorithm,
                    ..listed.clone()
                });
            }
            found.out.push(listed);
        }
    }

    /// The words of the page that are nowhere in what is read of it: neither in a list of steps nor outside of the lists, and not in something that
    /// is left out for a reason, such as a note.
    pub fn lost(&self) -> Vec<Lost> {
        fn numbers(element: &Element, out: &mut BTreeSet<usize>) {
            for node in &element.children {
                match node {
                    Node::Text(piece) => drop(out.insert(piece.number)),
                    Node::Element(child) => numbers(child, out),
                }
            }
        }
        fn of_steps(steps: &[Step], out: &mut BTreeSet<usize>) {
            for step in steps {
                of_text(&step.text, out);
                of_steps(&step.body, out);
            }
        }
        fn of_text(text: &Text, out: &mut BTreeSet<usize>) {
            out.extend(text.runs().iter().flat_map(|run| run.of.from.iter().copied()));
        }
        fn walk(
            element: &Element,
            said: &BTreeSet<usize>,
            heading: &mut String,
            page: &mut String,
            out: &mut Vec<Lost>,
        ) {
            for node in &element.children {
                match node {
                    Node::Text(piece) if !says_something(piece) || said.contains(&piece.number) => {}
                    Node::Text(piece) => {
                        let words = piece.split_whitespace().collect::<Vec<_>>().join(" ");
                        match out.last_mut() {
                            Some(last) if last.heading == *heading => last.words += &format!(" {words}"),
                            _ => out.push(Lost { heading: heading.clone(), page: page.clone(), words }),
                        }
                    }
                    Node::Element(child) if is_heading(child) => *heading = id_of_heading(child, element),
                    Node::Element(child) if is_a_note(child) || is_around(child) || is_example(child) => {}
                    Node::Element(child) => {
                        // The pages after the first are elements of its root.
                        let own = child.attribute(PAGE);
                        if !own.is_empty() {
                            *page = own.to_string();
                        }
                        walk(child, said, heading, page, out)
                    }
                }
            }
        }
        let mut said = BTreeSet::new();
        for listed in self.lists() {
            of_text(&listed.algorithm.intro, &mut said);
            of_steps(&listed.algorithm.steps, &mut said);
        }
        for other in self.others() {
            of_text(&other.text, &mut said);
        }
        // “This section is non-normative.” is why the section is left out.
        fn of_sections(element: &Element, out: &mut BTreeSet<usize>) {
            for child in element
                .children
                .iter()
                .filter_map(|node| if let Node::Element(child) = node { Some(child) } else { None })
            {
                match says_that_it_is_informative(child).is_some() {
                    true => numbers(child, out),
                    false => of_sections(child, out),
                }
            }
        }
        of_sections(&self.root, &mut said);
        // A block of IDL has its own reader.
        let mut open = vec![&self.root];
        while let Some(element) = open.pop() {
            if element.name == "pre" && has_code_of(element, &["idl"]) {
                numbers(element, &mut said);
            }
            open.extend(
                element
                    .children
                    .iter()
                    .filter_map(|node| if let Node::Element(child) = node { Some(child) } else { None }),
            );
        }
        let (mut heading, mut page) = ("start".to_string(), self.root.attribute(PAGE).to_string());
        let mut out = Vec::new();
        walk(&self.root, &said, &mut heading, &mut page, &mut out);
        let moved = |piece: &Piece| Lost {
            heading: "start".to_string(),
            page: self.root.attribute(PAGE).to_string(),
            words: piece.split_whitespace().collect::<Vec<_>>().join(" "),
        };
        out.extend(self.gone.iter().filter(|piece| says_something(piece)).map(moved));
        out
    }

    /// What the text says outside its lists of steps, in order: paragraphs, tables, blocks of IDL and of grammars.
    pub fn others(&self) -> Vec<Other> {
        let mut found = Found {
            out: Vec::new(),
            headings: Vec::new(),
            counts: BTreeMap::new(),
            ids: BTreeSet::new(),
            defined: None,
            before_the_box: None,
            in_a_remark: false,
            within: None,
            introduces: None,
            without_sections: false,
            page: self.root.attribute(PAGE).to_string(),
        };
        let mut out = Vec::new();
        self.others_in(&self.root, &mut found, &mut out);
        // What introduces a list of steps belongs to it, and has no name of its own.
        let intros: BTreeSet<&str> = self.lists().iter().map(|listed| &*listed.algorithm.intro).collect();
        let introduced: BTreeSet<&str> = self
            .lists()
            .iter()
            .flat_map(|listed| [listed.id.split('+').next().unwrap_or_default(), &listed.id])
            .collect();
        let mut counts: BTreeMap<(String, &'static str), usize> = BTreeMap::new();
        for other in &mut out {
            if other.kind != OtherKind::Paragraph
                || intros.contains(&*other.text)
                || other.ids.iter().any(|id| !introduced.contains(id.as_str()))
            {
                continue;
            }
            let asks =
                crate::prose::sentences(&other.text).iter().any(|sentence| crate::prose::asks(sentence));
            let kind = if asks { "requirement" } else { "prose" };
            let n = counts.entry((other.heading.clone(), kind)).or_default();
            *n += 1;
            other.name = Some(format!("{}/{kind}-{n}", other.heading));
        }
        out
    }

    /// The same, made once.
    pub fn said(&self) -> &[Other] {
        self.said.get_or_init(|| self.others())
    }

    /// The warnings, the open questions and the figures in a list of steps or in a table.
    fn remarks_in(&self, element: &Element, found: &mut Found, out: &mut Vec<Other>) {
        for node in &element.children {
            match node {
                Node::Element(child) if is_a_note(child) || is_example(child) => {}
                Node::Element(child) if is_a_remark(child) => self.remark(child, found, out),
                Node::Element(child) => self.remarks_in(child, found, out),
                Node::Text(_) => {}
            }
        }
    }

    /// What a warning, an open question or a figure says.
    fn remark(&self, element: &Element, found: &mut Found, out: &mut Vec<Other>) {
        let before = std::mem::replace(&mut found.in_a_remark, true);
        self.others_in(element, found, out);
        found.in_a_remark = before;
    }

    fn others_in(&self, element: &Element, found: &mut Found, out: &mut Vec<Other>) {
        let around = found.within;
        found.within = around.or(why_apart(element));
        self.others_of(element, found, out);
        found.within = around;
    }

    fn others_of(&self, element: &Element, found: &mut Found, out: &mut Vec<Other>) {
        // The terms of a list, up to their description, and what introduces the list.
        let mut terms: Vec<String> = Vec::new();
        let mut described = false;
        let before = out.len().checked_sub(1);
        // The words that are in no block of their own, up to the next one.
        let mut loose: Vec<&Node> = Vec::new();
        for (i, node) in element.children.iter().enumerate() {
            let child = match node {
                Node::Element(child) if !is_inline(child) => child,
                node => {
                    loose.push(node);
                    continue;
                }
            };
            let words = std::mem::take(&mut loose);
            let ids = definitions_in(element, words.iter().copied());
            add_other(OtherKind::Paragraph, prose_of(words), ids, found, out);
            found.turn(child);
            let class = |names: &[&str]| names.iter().any(|name| child.has_class(name));
            if is_a_note(child) || is_around(child) || is_example(child) {
                continue;
            }
            // In a block that is set apart, “this section” is that block.
            if let Some(about) = informative(child, &element.children[..i]).filter(|_| found.within.is_none())
            {
                let heading = found.headings.last().map_or("start", |(_, id, ..)| id.as_str());
                for other in out.iter_mut().filter(|one| about == About::Above && one.heading == heading) {
                    other.aside = other.aside.or(Some(INFORMATIVE));
                }
                found.is_informative(about);
                if about != About::Itself {
                    continue;
                }
                let ids = dfn_ids(child);
                found.within = Some(INFORMATIVE);
                add_other(OtherKind::Paragraph, prose(&child.children), ids, found, out);
                found.within = None;
                continue;
            }
            if says_that_it_is_normative(child) {
                found.is_normative();
            }
            if is_heading(child) {
                found.enter(child, element);
                // “4.8.3 The ⟦`img`⟧ element” (HTML §4.8.3)
                let ids = dfn_ids(child);
                if !ids.is_empty() {
                    found.introduces = Some(TITLE);
                    add_other(OtherKind::Paragraph, prose(&child.children), ids, found, out);
                    found.introduces = None;
                }
                continue;
            }
            let is_list = child.name == "ol" || child.name == "dl" && child.has_class("switch");
            // The lists of steps are units of their own (`lists`).
            if is_list
                && !found.in_a_remark
                && do_something(&if child.name == "dl" { cases_of(child) } else { steps(child) })
            {
                self.remarks_in(child, found, out);
                continue;
            }
            let has = |names: &[&str]| has_code_of(child, names);
            let kind = match child.name.as_str() {
                "table" if class(&["propdef", "descdef", "elementdef", "definition"]) => OtherKind::Property,
                "table" => OtherKind::Table,
                "pre" if has(&["idl"]) => OtherKind::Idl,
                "pre" if has(&["cddl", "grammar", "abnf", "language-abnf", "prod", "railroad", "syntax"]) => {
                    OtherKind::Production
                }
                "pre" if has(&["css", "lang-css", "language-css"]) => OtherKind::Css,
                // Code in another language, or words as they are.
                "pre" => OtherKind::Code,
                _ if is_a_remark(child) => {
                    self.remark(child, found, out);
                    continue;
                }
                "dt" => {
                    if std::mem::take(&mut described) {
                        terms.clear();
                    }
                    terms.extend(dfn_ids(child));
                    found.introduces = is_described(&element.children[i + 1..]).then_some(TERM);
                    self.others_in(child, found, out);
                    found.introduces = None;
                    continue;
                }
                "dd" => {
                    described = true;
                    let first = out.len();
                    self.others_in(child, found, out);
                    // A list of terms in it says what each of those is, and not what this one is: “[[state]], initially *"valid"* | *"valid"* | The adapter can be used …”
                    let is_a_list = child
                        .children
                        .iter()
                        .find_map(|node| if let Node::Element(first) = node { Some(first) } else { None })
                        .is_some_and(|first| first.name == "dl");
                    if let Some(one) = out.get_mut(first).filter(|_| !is_a_list) {
                        (one.terms, one.before) = (terms.clone(), before);
                    }
                    continue;
                }
                _ => {
                    let first = out.len();
                    self.others_in(child, found, out);
                    let before = first.checked_sub(1).filter(|at| {
                        let one = &out[*at];
                        child.name == "ul" && one.kind == OtherKind::Paragraph && one.text.ends_with(':')
                    });
                    if let Some(before) = before {
                        out[before].points = Text::join(&points(child), " ");
                        out[first..]
                            .iter_mut()
                            .filter(|one| one.point_of.is_none())
                            .for_each(|one| one.point_of = Some(before));
                    }
                    continue;
                }
            };
            let text = match kind {
                OtherKind::Table | OtherKind::Property => whole_table(child),
                OtherKind::Idl => crate::idl::text_of(child).as_str().into(),
                _ => prose(&child.children),
            };
            // What a block of IDL or of a grammar defines is what it consists of.
            let ids =
                if matches!(kind, OtherKind::Table | OtherKind::Property) { dfn_ids(child) } else { vec![] };
            let first = out.len();
            let around = found.within;
            found.within = around.or(why_apart(child));
            if kind == OtherKind::Code {
                let heading = found.headings.last().map(|(_, id, ..)| id.as_str()).unwrap_or_default();
                // What stands in front of it, or in front of the box that it is in.
                let front =
                    element.children[..i].iter().rev().map(|node| words_of(std::slice::from_ref(node)));
                let above = out.last().filter(|one| one.heading == heading).map(|one| one.text.to_string());
                let front = front.chain(above).find(|words| !words.is_empty()).unwrap_or_default();
                found.within =
                    found.within.or(is_shown(child, element, &front, &found.headings).then_some(SHOWN));
            }
            add_other(kind, text, ids, found, out);
            if let Some(one) = out.get_mut(first).filter(|one| one.kind == OtherKind::Table) {
                one.rows = cells_of(child);
            }
            if child.name == "table" {
                self.remarks_in(child, found, out);
            }
            found.within = around;
        }
        let ids = definitions_in(element, loose.iter().copied());
        add_other(OtherKind::Paragraph, prose_of(loose), ids, found, out);
    }

    /// The numbers of the sections, by the ids that `others` and `lists` give their headings.
    pub fn numbers(&self) -> BTreeMap<String, String> {
        fn go(element: &Element, out: &mut BTreeMap<String, String>) {
            for node in &element.children {
                let Node::Element(child) = node else { continue };
                if !is_heading(child) {
                    go(child, out);
                    continue;
                }
                let is_its_number = |node: &&Node| is_number(node);
                let number = child
                    .children
                    .iter()
                    .find(is_its_number)
                    .map(|node| prose(std::slice::from_ref(node)).trim().trim_end_matches('.').to_string())
                    .or_else(|| number_in_words(&title_of(child)));
                out.entry(id_of_heading(child, element)).or_insert(number.unwrap_or_default());
            }
        }
        let mut out = BTreeMap::new();
        go(&self.root, &mut out);
        out
    }

    /// Every definition of the page, in order.
    pub fn definitions(&self) -> Vec<Definition> {
        let mut out = Vec::new();
        let mut blocks = Vec::new();
        self.definitions_in(&self.root, &mut blocks, false, &mut out);
        out
    }

    fn definitions_in<'a>(
        &'a self,
        element: &'a Element,
        blocks: &mut Vec<(&'a Element, usize, &'a Element)>,
        values: bool,
        out: &mut Vec<Definition>,
    ) {
        // The last paragraph, for the list after it.
        let mut before: Option<&Element> = None;
        for (i, node) in element.children.iter().enumerate() {
            let Node::Element(child) = node else { continue };
            if child.has_class("index") || child.has_class("toc") {
                continue;
            }
            let block = is_block(child) || child.name == "td" || is_heading(child);
            if block {
                blocks.push((child, i, element));
            }
            // The definition of an element is in a heading that has the id: “The ⟦`img`⟧ element”.
            let around = || {
                blocks.last().filter(|(e, ..)| is_heading(e)).map(|(e, ..)| own_ids(e)).unwrap_or_default()
            };
            if child.name == "dfn"
                && let Some(id) = own_ids(child).into_iter().chain(ids_in(child)).chain(around()).next()
                && let Some(&(paragraph, place, parent)) = blocks.last()
            {
                // The sentence is the paragraph's own: what lists under it say is not part of it.
                let own = paragraph.children.iter().filter(|node| match node {
                    Node::Element(e) => !matches!(e.name.as_str(), "ol" | "ul" | "dl" | "table" | "pre"),
                    Node::Text(_) => true,
                });
                // “`href`”, and not “close a `p` element”.
                let is_code_word = |node: &Node| match node {
                    Node::Element(e) => e.name == "code",
                    Node::Text(text) => text.trim().is_empty(),
                };
                let is_code = !child.children.is_empty() && child.children.iter().all(is_code_word)
                    || paragraph.name == "pre"
                    || paragraph.children.iter().any(|node| matches!(node, Node::Element(e) if e.name == "code" && e.children.contains(&Node::Element(child.clone()))));
                let mut text = prose_of(own);
                let algorithm = self.algorithm(&id).ok();
                let steps = algorithm.as_ref().map_or(0, |a| a.steps.len());
                // “⟦Finish Job⟧” over a list that says what it is given.
                if is_heading(paragraph)
                    && let Some(given) = algorithm
                        .filter(|a| a.intro.contains(", given "))
                        .and_then(|a| Some(a.intro.piece(&a.intro[a.intro.find(", given ")?..])))
                {
                    text = Text::of(&[&text, &given]);
                }
                let is_item = matches!(paragraph.name.as_str(), "li" | "dt")
                    || matches!(paragraph.name.as_str(), "p" | "div")
                        && matches!(parent.name.as_str(), "li" | "dt");
                let _ = place;
                out.push(Definition {
                    id,
                    text,
                    words: prose(&child.children),
                    kind: child.attribute("data-dfn-type").to_string(),
                    of: child.attribute("data-dfn-for").to_string(),
                    steps,
                    is_code,
                    is_item: is_item && steps == 0,
                    is_value: is_item && steps == 0 && values,
                    is_title: is_heading(paragraph),
                });
            }
            let is_list = matches!(child.name.as_str(), "ul" | "ol" | "dl");
            if is_block(child) && !is_list {
                before = Some(child);
            }
            let says = |paragraph: &Element| lists_values(&prose(&paragraph.children));
            let values = if is_list { before.is_some_and(says) } else { values };
            self.definitions_in(child, blocks, values, out);
            if block {
                blocks.pop();
            }
        }
    }

    /// What a term is, by the first paragraph of its description, with the paragraph in front of the list of terms.
    pub fn described_as(&self, id: &str) -> Option<(&Other, Option<&Other>)> {
        let one = self.said().iter().find(|one| one.terms.iter().any(|term| term == id))?;
        Some((one, one.before.map(|at| &self.said()[at])))
    }

    /// What the definition with an id belongs to, as its mark says: `data-dfn-for`.
    pub fn is_for(&self, id: &str) -> Option<String> {
        let mut element = &self.root;
        for &place in self.ids.get(id)? {
            let Node::Element(child) = &element.children[place] else { return None };
            element = child;
        }
        let of = element.attribute("data-dfn-for");
        (!of.is_empty()).then(|| of.to_string())
    }

    /// Whether a paragraph right under a heading says something, by itself or with the points behind it. What belongs to a list of steps is no such paragraph.
    pub fn says_under(&self, heading: &str, words: &str) -> bool {
        let says = |other: &Other| other.text.contains(words) || other.with_points().contains(words);
        self.said().iter().any(|other| other.heading == heading && says(other))
    }

    /// Whether a note right behind the paragraph of a definition says something. What an implementation may do is often said there:
    /// “Note: Depending on the GPU hardware, ⟦framebuffer memory⟧ may be the memory allocated by the attachment textures” (WebGPU §17.1).
    pub fn says_in_a_note(&self, id: &str, words: &str) -> bool {
        let Ok((_, place, parent)) = self.around(id) else { return false };
        let behind = parent.children[place + 1..].iter().filter_map(|node| match node {
            Node::Element(element) => Some(element),
            Node::Text(_) => None,
        });
        behind.take_while(|element| is_a_note(element)).any(|note| step(&note.children).text.contains(words))
    }

    /// Where the words of `paragraph` are in what the page says (`said`): in one paragraph, or also in the description of a term and in the points behind it.
    pub fn places(&self, id: &str) -> BTreeSet<usize> {
        let pieces = |text: &Text| -> BTreeSet<usize> {
            text.runs().iter().flat_map(|run| run.of.from.iter().copied()).collect()
        };
        let there = self.paragraph(id).map(|text| pieces(&text)).unwrap_or_default();
        let is_there = |other: &Other| {
            other.text.runs().iter().any(|run| run.of.from.iter().any(|piece| there.contains(piece)))
        };
        let places = self.said().iter().enumerate().filter(|(_, other)| is_there(other));
        places.map(|(at, _)| at).collect()
    }

    /// The text of the paragraph around a definition, or of a step of an algorithm: `id#2.1`. What a term is, its description says, with whatever
    /// paragraphs that has: “⟦SVG elements⟧ | Any element in the SVG namespace.” (SVG 2 §5.1.3)
    pub fn paragraph(&self, id: &str) -> Result<Text> {
        // `section/3`: a list that no id names, whose introduction is the paragraph.
        let is_a_list = || !self.has(id) && self.lists().iter().any(|listed| listed.id == id);
        match id.contains('#') || is_a_list() {
            true => Ok(self.algorithm(id)?.intro),
            false => {
                let (paragraph, place, parent) = self.around(id)?;
                let text = step(&paragraph.children).text;
                // “… when all of the following conditions are true:” (HTML §8.1.3.4) goes on with the points after it.
                let next = parent.children[place + 1..].iter().find(|node| match node {
                    Node::Element(element) => !aside(element),
                    Node::Text(text) => !text.trim().is_empty(),
                });
                match next {
                    Some(Node::Element(list)) if list.name == "ul" && text.ends_with(':') => {
                        Ok(Text::of(&[&text, &" ", &Text::join(&points(list), " ")]))
                    }
                    _ if paragraph.name == "dt" => {
                        let more = parent.children[place + 1..].iter().filter_map(|node| match node {
                            Node::Element(element) if !aside(element) => Some(element),
                            _ => None,
                        });
                        // Terms one after the other have one description.
                        let mut more = more.skip_while(|element| element.name == "dt").peekable();
                        match more.next_if(|element| element.name == "dd") {
                            Some(description) => Ok(Text::of(&[
                                &prose(&paragraph.children),
                                &" | ",
                                &step(&description.children).text,
                            ])),
                            None => Ok(text),
                        }
                    }
                    _ => Ok(text),
                }
            }
        }
    }

    /// The algorithm a definition names. `id#2.1` is what the first step under its second step says: that
    /// step introduces the ones under it.
    pub fn algorithm(&self, name: &str) -> Result<Algorithm> {
        let (id, path) = name.split_once('#').map_or((name, None), |(id, path)| (id, Some(path)));
        let mut found = self.whole(id)?;
        for digit in path.iter().flat_map(|path| path.split('.')) {
            let place: usize = digit.parse().with_context(|| format!("`{name}`"))?;
            ensure!((1..=found.steps.len()).contains(&place), "no step `{name}`");
            let step = found.steps.swap_remove(place - 1);
            found = Algorithm { intro: step.text, steps: step.body, after: vec![] };
        }
        Ok(found)
    }

    /// The first list of steps in the description of a term, when the term defines `id` and nothing in the description introduces the list
    /// by an id of its own.
    fn described(&self, id: &str, parent: &Element, place: usize) -> Option<Algorithm> {
        fn first(element: &Element) -> Option<(&Element, usize)> {
            element.children.iter().enumerate().find_map(|(i, node)| match node {
                Node::Element(child) if aside(child) => None,
                Node::Element(child) if child.name == "ol" => Some((element, i)),
                Node::Element(child) => first(child),
                Node::Text(_) => None,
            })
        }
        let after = parent.children[place + 1..].iter().find_map(|node| match node {
            Node::Element(e) if e.name == "dd" => Some(e),
            _ => None,
        })?;
        let (at, i) = first(after)?;
        let intro = at.children[..i].iter().rev().find_map(|node| match node {
            Node::Element(e) if !aside(e) && !is_heading(e) => {
                Some(step(&e.children).text).filter(|text| !text.is_empty())
            }
            _ => None,
        });
        let Node::Element(term) = &parent.children[place] else { return None };
        members_in(term).iter().any(|member| member == id).then(|| Algorithm {
            intro: intro.unwrap_or_else(|| prose(&term.children)),
            steps: steps_of(&at.children, i).0,
            after: vec![],
        })
    }

    /// The algorithm that a definition names, for this one where several share a list: see `appropriate`.
    fn whole(&self, id: &str) -> Result<Algorithm> {
        let mut found = self.as_written(id)?;
        if !found.steps.is_empty()
            && let Ok((paragraph, ..)) = self.around(id)
        {
            let all = algorithms_of(paragraph);
            if let Some(one) = all.iter().find(|one| one.id == id).filter(|_| all.len() > 1) {
                found.steps.iter_mut().for_each(|step| {
                    appropriate(step, one);
                    for_others(step, one, &all);
                });
            }
        }
        Ok(found)
    }

    fn as_written(&self, id: &str) -> Result<Algorithm> {
        // `section/3`: a list that no id names.
        if !self.ids.contains_key(id)
            && id.rsplit_once('/').is_some_and(|(_, n)| n.parse::<usize>().is_ok())
            && let Some(listed) = self.lists().iter().find(|listed| listed.id == id)
        {
            return Ok(listed.algorithm.clone());
        }
        // `section/prose-3`: a paragraph that no id names. The lists have no such id, and ask here for others while they are made.
        let kind = id.rsplit_once('/').and_then(|(_, own)| own.split_once('-')).map(|(kind, _)| kind);
        if matches!(kind, Some("prose" | "requirement"))
            && !self.ids.contains_key(id)
            && let Some(one) = self.said().iter().find(|one| one.name.as_deref() == Some(id))
        {
            return Ok(Algorithm { intro: one.with_points(), steps: vec![], after: vec![] });
        }
        let (paragraph, place, parent) = self.around(id)?;
        if paragraph.name == "dt"
            && let Some(algorithm) = self.described(id, parent, place)
        {
            return Ok(algorithm);
        }
        if is_heading(paragraph) {
            return self.of_section(id, paragraph);
        }
        if paragraph.name == "ol" {
            // The list has the id: the paragraph before it introduces it.
            let before = parent.children[..place].iter().rev().find_map(|node| match node {
                Node::Element(element) if element.name == "p" && !aside(element) => Some(element),
                _ => None,
            });
            let before = before.with_context(|| format!("nothing introduces `{id}`"))?;
            let (steps, _) = steps_of(&parent.children, place);
            return Ok(Algorithm { intro: prose(&before.children), steps, after: vec![] });
        }
        if paragraph.name == "div" {
            // The words and the list are both in the block.
            let nodes = &paragraph.children;
            let is_list = |node: &Node| matches!(node, Node::Element(e) if matches!(e.name.as_str(), "ol" | "dl") && !aside(e));
            let Some(place) = nodes.iter().position(is_list) else {
                return Ok(Algorithm { intro: step(nodes).text, steps: vec![], after: vec![] });
            };
            let (steps, next) = match &nodes[place] {
                Node::Element(list) if list.name == "dl" => {
                    (with_labels(cases::switch(&step(&nodes[..place]).text, cases_of(list))), place + 1)
                }
                _ => steps_of(nodes, place),
            };
            return Ok(Algorithm { intro: step(&nodes[..place]).text, steps, after: texts(&nodes[next..]) });
        }
        let mut intro = prose(&paragraph.children);
        let mut found = Vec::new();
        for (i, node) in parent.children.iter().enumerate().skip(place + 1) {
            match node {
                Node::Text(text) => ensure!(text.trim().is_empty(), "text after the introduction of `{id}`"),
                Node::Element(element) if element.name == "ol" => {
                    found = steps_of(&parent.children, i).0;
                    break;
                }
                Node::Element(element) if element.name == "dl" => {
                    found = with_labels(cases::switch(&intro, cases_of(element)));
                    break;
                }
                Node::Element(element)
                    if intro.trim_end().ends_with(':')
                        && let Some(at) = list_in_a_box(element) =>
                {
                    found = match &element.children[at] {
                        Node::Element(list) if list.name == "dl" => cases::switch(&intro, cases_of(list)),
                        _ => steps_of(&element.children, at).0,
                    };
                    break;
                }
                // “… if all of the following are true:” goes on with the points after it.
                Node::Element(element) if element.name == "ul" && intro.ends_with(':') => {
                    intro = Text::of(&[&intro, &" ", &Text::join(&points(element), " ")]);
                    break;
                }
                Node::Element(element) if aside(element) => {}
                Node::Element(_) => break,
            }
        }
        Ok(Algorithm { intro, steps: found, after: vec![] })
    }
}

impl Standard {
    /// The algorithm that a heading names: the first list of steps after it, up to the next heading or the next section.
    /// The heading can be in a block of its own in front of the rest of its section.
    fn of_section(&self, id: &str, heading: &Element) -> Result<Algorithm> {
        let path = self.ids.get(id).with_context(|| format!("the standard has no id `{id}`"))?;
        let mut element = &self.root;
        let mut after = None;
        for &place in path {
            let Node::Element(child) = &element.children[place] else { bail!("`{id}` is not an element") };
            if is_heading(child) && !is_only_a_heading(element) || is_only_a_heading(child) {
                after = Some(&element.children[place + 1..]);
            }
            element = child;
        }
        let parts = after.with_context(|| format!("nothing follows the heading `{id}`"))?;
        // The number of the section is not part of its name.
        let name = || prose_of(heading.children.iter().filter(|node| !is_number(node)));
        let mut intro = None;
        for (i, node) in parts.iter().enumerate() {
            let Node::Element(element) = node else { continue };
            match element.name.as_str() {
                _ if aside(element) => {}
                "dl" if input(element).is_some() => {
                    intro = input(element).map(|given| Text::of(&[&name(), &given]))
                }
                "p" => intro = Some(prose(&element.children)),
                "ol" => {
                    let intro = intro.unwrap_or_else(name);
                    return Ok(Algorithm { intro, steps: steps_of(parts, i).0, after: vec![] });
                }
                "div" if is_algorithm(element) => {
                    // The words and the list are both in the block.
                    let is_list = |node: &Node| matches!(node, Node::Element(list) if list.name == "ol" && !aside(list));
                    if let Some(place) = element.children.iter().position(is_list) {
                        let given = element.children[..place]
                            .iter()
                            .find_map(|node| if let Node::Element(e) = node { input(e) } else { None });
                        let intro = match given {
                            Some(given) => Text::of(&[&name(), &given]),
                            None => step(&element.children[..place]).text,
                        };
                        let (steps, next) = steps_of(&element.children, place);
                        return Ok(Algorithm { intro, steps, after: texts(&element.children[next..]) });
                    }
                }
                "section" => break,
                _ if is_heading(element) || is_only_a_heading(element) => break,
                _ => {}
            }
        }
        bail!("the section of `{id}` has no steps")
    }
}

/// What an algorithm takes, from a list with the title “Input”, as other texts say it: “, given _job_ (a job) and _promise_ (a promise or
/// null)”. “Input: None” is nothing.
fn input(list: &Element) -> Option<Text> {
    if list.name != "dl" {
        return None;
    }
    let mut takes: Option<Vec<Text>> = None;
    let mut is_input = false;
    for node in &list.children {
        let Node::Element(part) = node else { continue };
        let text = || prose(&part.children);
        match part.name.as_str() {
            "dt" => {
                is_input =
                    matches!(text().trim_matches([':', ' ']).to_lowercase().as_str(), "input" | "inputs");
                if is_input {
                    takes.get_or_insert_default();
                }
            }
            "dd" if is_input => {
                let text = text();
                // “_client_, a service worker client or null” (Service Workers “Appendix A: Algorithms”), “_x_, an optional boolean”
                let Some(end) = text.strip_prefix('_').and_then(|rest| rest.find('_')).map(|end| end + 2)
                else {
                    continue;
                };
                let what = text[end..].trim_start_matches([',', ':', ' ']);
                let what = text.piece(what.trim_end_matches('.'));
                let optional = if what.contains("optional") { "optional " } else { "" };
                let alias = text.slice(0, end);
                let said = if what.is_empty() {
                    Text::of(&[&optional, &alias])
                } else {
                    Text::of(&[&optional, &alias, &" (", &what, &")"])
                };
                takes.get_or_insert_default().push(said);
            }
            _ => {}
        }
    }
    Some(match takes?.as_slice() {
        [] => Text::default(),
        [one] => Text::of(&[&", given ", one]),
        [more @ .., last] => Text::of(&[&", given ", &Text::join(more, ", "), &", and ", last]),
    })
}

/// Why something is only for the reader, by what its text says of it.
const INFORMATIVE: &str = "the text says that its section is informative";
const OPEN_QUESTION: &str = "it is an open question of the text's editors";
const CAPTION: &str = "it is the caption of a figure";
const TERM: &str = "it is the term that the next paragraph describes";
const TITLE: &str = "it is the title of its section";

/// Whether the terms of a list in front of these nodes have a description that says something.
fn is_described(behind: &[Node]) -> bool {
    let elements =
        behind.iter().filter_map(|node| if let Node::Element(child) = node { Some(child) } else { None });
    let description = elements.skip_while(|child| child.name == "dt").take_while(|child| child.name == "dd");
    description.into_iter().any(|child| says_something(&all_said_of(child)))
}

/// What a description says without its notes and examples.
fn all_said_of(element: &Element) -> String {
    let mut out = String::new();
    for node in &element.children {
        match node {
            Node::Text(text) => out.push_str(text),
            Node::Element(child) if is_a_note(child) || is_example(child) || is_a_remark(child) => {}
            Node::Element(child) => out.push_str(&all_said_of(child)),
        }
    }
    out
}

/// Why nothing in a block is to be done, by the class that its text gives it: Web Animations and others put what is informative into a block of its own, in a section with
/// other sentences behind it. A part of a line belongs to its sentence.
fn why_apart(element: &Element) -> Option<&'static str> {
    let has = |classes: &[&str]| classes.iter().any(|class| element.has_class(class));
    let is_all = ["html", "body", "main"].contains(&element.name.as_str());
    match () {
        // Of a block of code it says that its production is not for the index: “Its argument grammar is:”, and there it stands.
        () if is_all || is_inline(element) || element.name == "pre" => None,
        () if has(&["informative", "informative-bg", "non-normative"]) => Some(INFORMATIVE),
        () if has(&["issue"]) => Some(OPEN_QUESTION),
        () if element.name == "figcaption" || element.name == "p" && has(&["caption"]) => Some(CAPTION),
        () => None,
    }
}

/// What a text calls informative.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum About {
    /// The section with those in it, or what is left of it: “This section is non-normative.” and “The remainder of this section is non-normative.”
    Section,
    /// What stands in front, and no other section: “This section (above) is not normative.” (CSS Box Alignment, CSS Images)
    Above,
    /// The section without those in it: “This section up to but not including its subsections is non-normative.” (CSS 2.1 §2.3)
    WithoutSections,
    /// The paragraph alone.
    Itself,
}

/// What a paragraph calls informative, by the words of it and by what stands in front of it in the same element.
fn informative(element: &Element, before: &[Node]) -> Option<About> {
    let about = says_that_it_is_informative(element)?;
    // Behind a block of IDL or a definition, “This section is non-normative. An author may desire to observe more than one CSS box. …” (Resize Observer §2.1) is not said of
    // what the section has defined, and there is more to come.
    let in_front = before
        .iter()
        .rev()
        .filter_map(|node| if let Node::Element(child) = node { Some(child) } else { None });
    let defines = |child: &Element| has_code_of(child, &["idl"]) || !dfn_ids(child).is_empty();
    let is_behind_others = in_front.take_while(|child| !is_heading(child)).any(defines);
    let is_plain = about == About::Section && !prose(&element.children).contains("remainder of this section");
    Some(if is_plain && is_behind_others { About::Itself } else { about })
}

/// Whether a paragraph only says that what stands behind it counts.
fn says_that_it_is_normative(element: &Element) -> bool {
    let says = ["This section is normative", "This appendix is normative"];
    element.name == "p" && says.contains(&prose(&element.children).trim_end_matches('.'))
}

/// What a paragraph calls informative by its words: “This section is non-normative.” Some leave the full stop out, some say why behind a comma.
fn says_that_it_is_informative(element: &Element) -> Option<About> {
    if element.name != "p" {
        return None;
    }
    let text = prose(&element.children);
    let sentence = text
        .split('.')
        .next()
        .unwrap_or_default()
        .replace(", and all its subsections, are", " and its subsections are");
    let (first, why) = sentence.split_once(',').unwrap_or((&sentence, ""));
    let first = first.trim_matches(['*', '(', ')', ' ']);
    let what = [
        "This section",
        "This subsection",
        "This sub-section",
        "This appendix",
        "This chapter",
        "The remainder of this section",
    ]
    .iter()
    .find_map(|start| first.strip_prefix(start))?;
    let said =
        ["non-normative", "not normative", "informative"].iter().find_map(|end| what.strip_suffix(end))?;
    let is_all = first.len() < 80 && !["except", "unless", "however"].iter().any(|but| why.contains(but));
    match said.trim() {
        _ if !is_all => None,
        "(above) is" => Some(About::Above),
        "up to but not including its subsections is" => Some(About::WithoutSections),
        // “This section (currently) is”, “This section and its subsections are”, “This section has been marked”, “This appendix is purely”
        said if ["is", "is purely", "is (currently)", "has been marked", "are"].contains(&said)
            || said.ends_with("subsections are")
            || said.ends_with("sub-sections are") =>
        {
            Some(About::Section)
        }
        _ => None,
    }
}

/// Why a section is about the text itself, by its title: what changed since another version, who helped, and what W3C asks for before it
/// recommends the text.
fn is_about_the_text(title: &str) -> Option<&'static str> {
    let title = title.to_lowercase();
    let is = |titles: &[&str]| titles.contains(&title.trim_end_matches('.'));
    let starts = |titles: &[&str]| titles.iter().any(|start| title.starts_with(start));
    // “Changes to other specifications” and “Changes in collapsed-borders mode” are something else.
    let changes = [
        "changes since",
        "changes from",
        "change log",
        "changelog",
        "change history",
        "recent changes",
        "substantive changes",
        "major changes",
        "minor changes",
        "earlier changes",
        "revision history",
    ];
    if is(&["changes", "history"]) || starts(&changes) {
        Some("its section says what has changed since another version")
    } else if is(&[
        "index",
        "indices",
        "issue summary",
        "issues index",
        "references",
        "bibliography",
        "terms index",
        "table of contents",
        "contents",
    ]) || starts(&[
        "contents of part ",
        "normative references",
        "informative references",
        "non-normative references",
        "terms defined ",
        "property index",
        "idl index",
        "index of ",
        "list of figures",
    ]) {
        Some("its section is an index or a list of references")
    } else if is(&["abstract", "document conventions", "copyright"]) {
        Some("its section says how the text is to be read")
    } else if is(&["intellectual property rights"]) {
        Some("its section says how the text is licensed")
    } else if starts(&["acknowledgement", "acknowledgment"]) {
        Some("its section says who helped")
    } else if starts(&[
        "cr exit criteria",
        "candidate recommendation exit criteria",
        "exit criteria",
        "status of this document",
    ]) {
        Some("its section says what W3C asks of the text")
    } else {
        None
    }
}

/// Whether an element is the block of one algorithm, as the tools mark it.
fn is_algorithm(element: &Element) -> bool {
    element.has_class("algorithm") || element.attributes.iter().any(|(name, _)| name == "data-algorithm")
}

/// Whether an element is a heading.
pub(crate) fn is_heading(element: &Element) -> bool {
    matches!(element.name.as_str(), "h1" | "h2" | "h3" | "h4" | "h5" | "h6")
}

/// Whether an element holds a heading, a link to it, and nothing else.
fn is_only_a_heading(element: &Element) -> bool {
    let mut parts = element.children.iter().filter_map(|node| match node {
        Node::Element(element) => Some(element),
        Node::Text(_) => None,
    });
    element.name == "div" && parts.next().is_some_and(is_heading) && parts.all(|part| part.name == "a")
}

/// Whether a part of a heading is the number of its section.
fn is_number(node: &Node) -> bool {
    matches!(node, Node::Element(element) if element.has_class("secno"))
}

/// Steps as text, for reading: two spaces deeper for each level.
pub fn show(steps: &[Step], depth: usize, out: &mut String) {
    for step in steps {
        let label = step.label.as_ref().map_or_else(String::new, |label| format!("[{label}] "));
        out.push_str(&format!("{}{label}{}\n", "  ".repeat(depth), step.text));
        show(&step.body, depth + 1, out);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR25: a list whose items do nothing is no algorithm, and each of its items counts for itself.
    #[test]
    fn a_list_that_does_nothing_is_no_algorithm() {
        let page = page(
            "<p>A <dfn id=x>month string</dfn> is:<ol><li>Four ASCII digits.<li>A U+002D HYPHEN-MINUS character (-).</ol>\
             <p>To <dfn id=y>do it</dfn>:<ol><li>↪ Four ASCII digits<ol><li>Return them.</ol></ol>",
        );
        let page = Standard::of(page.expect("a page"));
        assert_eq!(page.lists().iter().map(|listed| listed.id.as_str()).collect::<Vec<_>>(), ["y"]);
        let others: Vec<String> = page.others().iter().map(|other| other.text.to_string()).collect();
        assert_eq!(
            others,
            ["A month string is:", "Four ASCII digits.", "A U+002D HYPHEN-MINUS character (-).", "To do it:"]
        );
    }

    /// spec 004 FR25, spec 020 FR1: where a condition ends in “then” and has nothing under it, what it is about stands behind it in the same list, as in the algorithms beside UI Events (§11.7): those steps are its own.
    /// One that has steps under it, and one that says what is done, leave the next step where it is.
    #[test]
    fn steps_behind_an_open_condition_are_its_own() {
        let of = |items: &str| {
            let page = page(&format!("<p>To <dfn id=x>do it</dfn>:<ol>{items}</ol>")).expect("a page");
            let page = Standard::of(page);
            let steps = &page.lists()[0].algorithm.steps;
            steps.iter().map(|step| format!("{} {}", step.text, step.body.len())).collect::<Vec<_>>()
        };
        assert_eq!(
            of("<li>Ask.<li>If it is so, then<li>Do it.<li>Say it."),
            ["Ask. 0", "If it is so, then 2"]
        );
        assert_eq!(
            of("<li>If it is so, then<ol><li>Do it.</ol><li>Say it."),
            ["If it is so, then 1", "Say it. 0"]
        );
        assert_eq!(
            of("<li>If it is so, then do it.<li>Say it."),
            ["If it is so, then do it. 0", "Say it. 0"]
        );
        assert_eq!(of("<li>Ask.<li>If it is so, then"), ["Ask. 0", "If it is so, then 0"]);
    }

    /// spec 020 FR1: something is replaced wherever links start or end in it, and what starts there starts before what takes its place. For every short text it is
    /// what a reader does who goes on letter by letter.
    #[test]
    fn something_is_replaced_around_links() {
        fn by_letters(text: &[char], from: &[char], to: &str, out: &mut String) {
            let Some(first) = text.first() else { return };
            let (mut inside, mut found, mut end) = ([0, 0], 0, 0);
            while found < from.len() && end < text.len() {
                match LINK.iter().position(|mark| *mark == text[end]).filter(|_| end > 0) {
                    Some(mark) => inside[mark] += 1,
                    None if text[end] == from[found] => found += 1,
                    None => break,
                }
                end += 1;
            }
            if found < from.len() {
                out.push(*first);
                return by_letters(&text[1..], from, to, out);
            }
            let marks = |mark: usize| LINK[mark].to_string().repeat(inside[mark]);
            out.push_str(&format!("{}{to}{}", marks(0), marks(1)));
            by_letters(&text[end..], from, to, out);
        }
        let letters = ['a', 'b', 'é', LINK[0], LINK[1]];
        let mut texts = vec![Vec::new()];
        for start in 0.. {
            if texts[start].len() == 6 {
                break;
            }
            let longer = letters.map(|letter| [&texts[start][..], &[letter]].concat());
            texts.extend(longer);
        }
        assert_eq!(texts.len(), (5_usize.pow(7) - 1) / 4);
        for from in ["a", "ab", "éa", "aab", "bab"] {
            for text in &texts {
                let mut expected = String::new();
                by_letters(text, &from.chars().collect::<Vec<_>>(), "→", &mut expected);
                let text: String = text.iter().collect();
                assert_eq!(replaced(&text, from, "→"), expected, "{from:?} in {text:?}");
            }
        }
        let [open, close] = LINK;
        assert_eq!(replaced(&format!("A {open}b {close}."), " .", "."), format!("A {open}b.{close}"));
        assert_eq!(replaced(&format!("`{open}%A%{close}`"), "`%", "%"), format!("{open}%A%{close}`"));
        assert_eq!(replaced("a", "", "b"), "a");
    }

    /// spec 020 FR1: a list in the description of a member is about that member, and the next one in it has an introduction of its own.
    #[test]
    fn a_list_in_a_description_is_about_its_member() {
        let page = page(
            "<h2 id=s>Points</h2><dl><dt><dfn id=dom-x-y data-dfn-type=method data-dfn-for=X><code>y(<var>a</var>)</code></dfn>             <dd><p>It is new.</p><ol><li>Return <var>a</var>.</ol><p>What it calls:</p><ol><li>Return null.</ol>             <dt><dfn id=term>a term</dfn><dd><ol><li>Return 1.</ol></dl>",
        );
        let page = Standard::of(page.expect("a page"));
        let found: Vec<(&str, String)> = page
            .lists()
            .iter()
            .map(|listed| (listed.id.as_str(), listed.algorithm.intro.to_string()))
            .collect();
        assert_eq!(
            found,
            [
                ("dom-x-y", "It is new.".to_string()),
                ("s/2", "What it calls:".to_string()),
                ("s/3", "Points".to_string())
            ]
        );
    }

    /// spec 020 FR1, spec 004 FR25: a warning and an open question of a text are units of it, also those in a list of steps, and the words of one
    /// inside of a sentence belong to the sentence. Notes and examples are for the reader.
    #[test]
    fn warnings_and_open_questions_are_the_texts() {
        let page = page(
            "<h2 id=s>Steps</h2><ol><li><p>Return <var>x</var><span class=XXX>, in what order?</span></p><p class=note>One.</p>\
             <p class=warning>Two.</p></ol><p class=XXX>Three.</p><p class=example>Four.</p><div class=issue><ol><li>Five.</ol></div>",
        );
        let page = Standard::of(page.expect("a page"));
        let steps: Vec<&str> =
            page.lists().iter().flat_map(|listed| &listed.algorithm.steps).map(|step| &*step.text).collect();
        assert_eq!(steps, ["Return _x_, in what order?"]);
        let others: Vec<String> = page.others().iter().map(|other| other.text.to_string()).collect();
        assert_eq!(others, ["Two.", "Three.", "Five."]);
    }

    /// spec 020 FR1, spec 004 FR25: a text says of a block that it is informative, an open question or the caption of a figure, by the class that it gives it, and
    /// what stands behind the block in the same section counts all the same. The words of a sentence are no block.
    #[test]
    fn a_text_sets_blocks_apart() {
        let page = page(
            "<h2 id=s>Steps</h2><p>One.</p><div class=informative><p>Two.</p><p>This section is non-normative.</p><table><tr><td>Three.</table></div>\
             <p>Four <span class=issue>and what else?</span></p><div class=issue><p>Five.</p></div><p class=caption>Six.</p>\
             <figure><p>Seven.</p><figcaption>Eight.</figcaption></figure><ol class=informative><li>Return 1.</ol><p>Nine.</p>\
             <h2 id=t class=non-normative>More</h2><p>Ten.</p><h2 id=u>Others</h2><p>Eleven.</p>",
        );
        let page = Standard::of(page.expect("a page"));
        let others: Vec<(String, Option<&str>)> =
            page.others().iter().map(|other| (other.text.to_string(), other.aside)).collect();
        let why = |words: &str| {
            others
                .iter()
                .find(|(text, _)| text.contains(words))
                .unwrap_or_else(|| panic!("{words} {others:?}"))
                .1
        };
        for words in ["One.", "Four and what else?", "Nine.", "Eleven."] {
            assert_eq!(why(words), None, "{words}");
        }
        for (words, reason) in [
            ("Two.", INFORMATIVE),
            ("Three.", INFORMATIVE),
            ("Five.", OPEN_QUESTION),
            ("Six.", CAPTION),
            ("Eight.", CAPTION),
            ("Ten.", INFORMATIVE),
        ] {
            assert_eq!(why(words), Some(reason), "{words}");
        }
        let lists: Vec<_> = page.lists().iter().map(|listed| listed.aside).collect();
        assert_eq!(lists, [Some(INFORMATIVE)]);
    }

    /// spec 020 FR1, spec 004 FR25: a term in front of its description, and a title that defines what its section is about, say nothing by themselves. A term whose
    /// description has only a note is one that nothing else is said of.
    #[test]
    fn terms_and_titles_say_nothing_by_themselves() {
        let page = page(
            "<h2 id=s>The <dfn id=box>box</dfn> of a page</h2><p>It has four sides.</p>\
             <dl><dt><dfn id=a>thin</dfn><dt><dfn id=b>narrow</dfn><dd>One side.<dt><dfn id=c>wide</dfn><dd><p class=note>Not yet.</p><dt><dfn id=d>high</dfn></dl>",
        );
        let page = Standard::of(page.expect("a page"));
        let others = page.others();
        let why = |id: &str| {
            others.iter().find(|other| other.ids.iter().any(|own| own == id)).expect(id).introduces
        };
        assert_eq!(
            (why("box"), why("a"), why("b"), why("c"), why("d")),
            (Some(TITLE), Some(TERM), Some(TERM), None, None)
        );
        let said: Vec<String> = others
            .iter()
            .filter(|other| other.introduces.is_none())
            .map(|other| other.text.to_string())
            .collect();
        // Nothing else is said of them, and who reads the page for something of its own finds them as before.
        assert!(others.iter().all(|other| other.aside.is_none()));
        assert!(
            said.contains(&"It has four sides.".to_string()) && said.contains(&"One side.".to_string()),
            "{said:?}"
        );
    }

    /// spec 020 FR1, spec 004 FR25: in what words a text says that a section is informative. One that is so but for something counts.
    #[test]
    fn a_section_says_that_it_is_informative() {
        let says = |words: &str| {
            let page = page(&format!("<h2 id=s>Points</h2><p>{words}</p><p>Something else.</p>"));
            let page = Standard::of(page.expect("a page"));
            page.others().last().expect("a paragraph").aside == Some(INFORMATIVE)
        };
        for words in [
            "This section is non-normative.",
            "<i>This section is not normative.</i>",
            "(This section is informative)",
            "This section is (currently) non-normative.",
            "This section and its subsections are not normative.",
            "This section, and all its subsections, are non-normative.",
            "This section has been marked non-normative.",
            "This chapter is non-normative, as it only repeats what the others say.",
            "The remainder of this section is informative.",
            "This appendix is <em>informative</em>. It has examples.",
        ] {
            assert!(says(words), "{words}");
        }
        for words in [
            "This section is normative.",
            "This section is informative, except for the last table.",
            "This section is non-normative, unless a host language says something else.",
            "The first example of this section is informative.",
            "This section says which of the others are informative.",
        ] {
            assert!(!says(words), "{words}");
        }
    }

    /// spec 020 FR1, spec 004 FR25: “This section (above) is not normative.” is said of what stands in front of it, and one “up to but not including its subsections” says nothing of
    /// these. Behind what a section has defined, a paragraph that calls the section informative means itself.
    #[test]
    fn a_text_says_what_of_a_section_is_informative() {
        let counts = |words: &str| {
            let page = page(words);
            let page = Standard::of(page.expect("a page"));
            let lists = page
                .lists()
                .iter()
                .filter(|listed| listed.aside.is_none())
                .map(|listed| listed.algorithm.intro.to_string());
            let others = page
                .others()
                .into_iter()
                .filter(|other| other.aside.is_none() && other.kind == OtherKind::Paragraph);
            others.map(|other| other.text.to_string()).chain(lists).collect::<Vec<_>>()
        };
        let above = "<h2 id=s>Points</h2><p>One.</p><p>To <dfn id=a>do it</dfn>:<ol><li>Return 1.</ol><p><em>This section (above) is not normative.</em></p>\
                     <h3 id=t>More</h3><p>Two.</p>";
        assert_eq!(counts(above), ["Two."]);
        let alone = "<h2 id=s>Points</h2><p>This section up to but not including its subsections is non-normative.</p><p>One.</p><h3 id=t>More</h3><p>Two.</p>\
                     <h2 id=u>Others</h2><p>Three.</p>";
        assert_eq!(counts(alone), ["Two.", "Three."]);
        let behind = "<h2 id=s>Points</h2><p>The <dfn id=point>point</dfn> is new.</p><p>This section is non-normative. An author may want two.</p><p>One.</p>";
        assert_eq!(counts(behind), ["The point is new.", "One."]);
        let rest = "<h2 id=s>Points</h2><p>The <dfn id=point>point</dfn> is new.</p><p>The remainder of this section is non-normative.</p><p>One.</p>";
        assert_eq!(counts(rest), ["The point is new."]);
        // SMIL Animation §3.6.4
        let both = "<h2 id=s>Points</h2><p><em>This section is informative</em></p><p>One.</p><p><em>This section is normative</em></p><p>Two.</p>";
        assert_eq!(counts(both), ["This section is normative", "Two."]);
    }

    /// spec 020 FR1, spec 004 FR25: what an informative section declares counts, for browsers have it: `initUIEvent()` stands in one (UI Events §6.1). Which browsers have
    /// something stands beside a text, in a box that is none of its words.
    #[test]
    fn declarations_count_and_boxes_do_not() {
        let page = page(
            "<h2 id=s>Points</h2><p>This section is informative.</p><p>One.</p><pre class=idl>interface A { undefined f(); };</pre>\
             <aside class=mdn><p>This feature is in all major engines.</p><table><tr><td>Browser</table></aside><details class=mdn-anno><p>Two.</p></details>",
        );
        let page = Standard::of(page.expect("a page"));
        let others: Vec<(OtherKind, bool)> =
            page.others().iter().map(|other| (other.kind, other.aside.is_none())).collect();
        assert_eq!(others, [(OtherKind::Paragraph, false), (OtherKind::Idl, true)]);
    }

    /// spec 020 FR1, spec 004 FR25: a block of code says something of its own, in whatever language, unless something calls it an example: its class or that of the box around it, the sentence in front of it, or a
    /// heading above it. A whole document is one without a word.
    #[test]
    fn a_block_of_code_counts_unless_it_is_called_an_example() {
        let counts = |html: &str| {
            let page = page(&format!("<h2 id=s>Points</h2>{html}")).expect("a page");
            let others = Standard::of(page).others();
            others
                .iter()
                .rfind(|other| other.kind == OtherKind::Code)
                .is_some_and(|other| other.aside.is_none())
        };
        // CSS Transforms 1, §8; CSS Color 4, §8.1; CSS Multi-column Layout 2, §3.4; CSS Counter Styles 3, §7.1.1
        assert!(counts("<dl><dt>comma-wsp<dd><pre>(wsp+ comma? wsp*) | (comma wsp*)</pre></dl>"));
        assert!(counts(
            "<p>To RGB.</p><pre class='lang-javascript highlight'>return [f(0), f(8), f(4)];</pre>"
        ));
        assert!(counts("<p>For example, it is 2. Else:</p><pre>N = 1</pre>"));
        assert!(counts("<p>Formal numbering (e.g. 壱阡):</p><pre>@counter-style x { }</pre>"));
        // CSS 2, §4.1.7, §12.2, §17.5.1; SVG 1.1, §8.3.6; CSS Painting API 1, §9
        assert!(!counts("<p>It is ignored. For example:</p><pre>h1, h2 {color: green }</pre>"));
        assert!(!counts("<p>Example. Of two. Their sum:</p><pre>a = 17</pre>"));
        assert!(!counts("<p>An ordinary paragraph such as:</p><pre>&lt;P&gt;It is long.&lt;/P&gt;</pre>"));
        assert!(!counts("<p>A cell spans into this row.</p><pre>&lt;!DOCTYPE HTML&gt;&lt;TABLE&gt;</pre>"));
        assert!(!counts("<p>Its width:</p><div class=exampleInner><pre>&lt;a&gt;</pre></div>"));
        assert!(!counts("<p>Its width:</p><pre class='illegal highlight'>a</pre>"));
        assert!(!counts(
            "<h3 id=example-1>A circle</h3><p>It can move.</p><pre>paint(circle)</pre><p>And:</p><pre>x</pre>"
        ));
    }

    /// spec 020 FR1: a note, a warning or an open question between a definition and its steps does not take them away from it, whatever id it has.
    #[test]
    fn a_remark_introduces_no_steps() {
        for class in ["issue", "warning", "note"] {
            let page = page(&format!(
                "<h3 id=s><dfn id=hit>hit</dfn></h3><p class={class} id={class}-1>What of <var>x</var>:<ol><li>Return 1.</ol>"
            ));
            let page = Standard::of(page.expect("a page"));
            let lists: Vec<(&str, &str)> =
                page.lists().iter().map(|listed| (listed.id.as_str(), &*listed.algorithm.intro)).collect();
            assert_eq!(lists, [("hit", "hit")], "{class}");
        }
    }

    /// spec 020 FR1: a link to a section, to a property or to an element means that thing, and one to an algorithm or to a term means what is said there.
    #[test]
    fn some_links_are_to_things() {
        let page = Standard::parse(
            "<h2 id=hats>Hats</h2><p>The <dfn id=width data-dfn-type=property>width</dfn> of a hat, its <dfn id=wide data-dfn-type=value>wide</dfn>, and its <dfn id=brim>brim</dfn>.\
             <h3 id=wearing>To wear a hat</h3><ol><li>Return 1.</ol><h3 id=losing><dfn id=lose>Lose</dfn> a hat</h3><p>It is gone.",
        )
        .expect("a page");
        let are = ["hats", "width", "wide", "brim", "wearing", "losing", "lose", "nowhere"]
            .map(|id| page.is_a_thing(id));
        assert_eq!(are, [true, true, true, false, false, false, false, false]);
    }

    /// spec 020 FR1, spec 010 FR12: the name of a section is one word, so that each sentence under it can have a mark: an id with spaces has `_` there, and the definition in the heading keeps its own.
    #[test]
    fn a_heading_with_spaces_in_its_id_has_one_word_for_a_name() {
        let page = Standard::parse(
            "<h3 id=\"bend a hat\"><dfn id=bend-a-hat>bend a hat</dfn></h3><p>A hat must be bent.",
        )
        .expect("a page");
        assert!(page.has_a_heading("bend_a_hat") && !page.has_a_heading("bend a hat"));
        let names: Vec<_> = page.others().into_iter().filter_map(|other| other.name).collect();
        assert_eq!(names, ["bend_a_hat/requirement-1"]);
    }

    /// spec 020 FR1: a section is named by its id or, where it has none, by its number, and what it says is found with the points behind a paragraph. A list that no id names has its place in
    /// its section for a name, and its introduction is the paragraph.
    #[test]
    fn sections_without_an_id_have_names() {
        let text = "<h2>3. Hats</h2><h3>3.1 Brims</h3><p>A brim is one of these:<ul><li>wide<li>narrow</ul><p>To bend it:<ol><li>Return 1.</ol>";
        let page = Standard::parse(text).expect("a page");
        assert!(page.has_a_heading("3") && page.has_a_heading("3.1") && !page.has_a_heading("3.2"));
        assert_eq!(
            names_of_headings(text).expect("they are there").into_iter().collect::<Vec<_>>(),
            ["3", "3.1"]
        );
        assert!(
            page.says_under("3.1", "A brim is one of these:")
                && page.says_under("3.1", "these: • wide • narrow")
        );
        assert!(
            !page.says_under("3", "A brim is one of these:") && !page.says_under("3.1", "• narrow • wide")
        );
        assert_eq!(page.paragraph("3.1/1").expect("it is there").to_string(), "To bend it:");
        assert!(page.paragraph("3.1/2").is_err());
    }

    /// spec 020 FR1: a box that is drawn around a list, and has no name, takes the list from the paragraph in front of it no more than a line
    /// would. A box with a name is about itself, and a paragraph that says nothing of steps introduces none.
    #[test]
    fn a_box_around_a_list_belongs_to_the_paragraph_in_front_of_it() {
        let of = |text: &str| -> Vec<(String, String)> {
            let page = Standard::of(page(text).expect("a page"));
            page.lists()
                .iter()
                .map(|listed| (listed.id.clone(), listed.algorithm.intro.to_string()))
                .collect()
        };
        let steps = "<ol><li>Return 1.</ol></div>";
        let words = "<h2 id=s>Lists</h2><p>Whenever it is <dfn id=attach>attached</dfn>, these steps are run";
        assert_eq!(
            of(&format!("{words}:</p><div class=ready>{steps}")),
            [("attach".to_string(), "Whenever it is attached, these steps are run:".to_string())]
        );
        // The cases of a switch say what they are cases of in the words in front of it.
        let switch = "<dl class=switch><dt>a number</dt><dd>Return 1.</dd><dt>a string</dt><dd>Return 2.</dd></dl></div>";
        let depending = "<h2 id=s>Lists</h2><p>Whenever it is <dfn id=attach>attached</dfn>, these steps are run, depending on its type:</p>";
        assert_eq!(of(&format!("{depending}<div class=ready>{switch}"))[0].0, "attach");
        assert_eq!(of(&format!("{words}:</p><div id=own>{steps}"))[0].0, "own");
        assert_eq!(of(&format!("{words}.</p><div class=ready>{steps}"))[0].0, "s/1");
    }

    /// spec 020 FR1: what the description of a term says ends with it: a list after the terms is about none of them.
    #[test]
    fn a_term_has_only_its_own_description() {
        let page = page(
            "<h2 id=s>Points</h2><dl><dt><dfn id=dom-x-y data-dfn-type=attribute data-dfn-for=X><code>y</code></dfn><dd>Its place.</dl>\
             <p>Something else:</p><ol><li>Return 1.</ol>",
        );
        let page = Standard::of(page.expect("a page"));
        assert_eq!(page.lists().iter().map(|listed| listed.id.as_str()).collect::<Vec<_>>(), ["s"]);
    }

    /// spec 020 FR1: a list that is introduced for two members is one for each, and “`A` or `B` … as appropriate” is what the member is of.
    #[test]
    fn a_list_for_several_members_is_one_for_each() {
        let page = page(
            "<p>The <dfn id=dom-a-b data-dfn-type=method data-dfn-for=A><code>b()</code></dfn> and              <dfn id=dom-ax-b data-dfn-type=method data-dfn-for=AX><code>b()</code></dfn> methods, when invoked, must do this:</p>             <ol><li>Let <var>x</var> be a new <code>AX</code> or <code>A</code> object as appropriate.<li>Return <var>x</var>.</ol>",
        );
        let page = Standard::of(page.expect("a page"));
        let first = |id: &str| {
            page.lists()
                .iter()
                .find(|listed| listed.id == id)
                .map(|listed| listed.algorithm.steps[0].text.to_string())
        };
        assert_eq!(page.lists().len(), 2);
        assert_eq!(first("dom-a-b").as_deref(), Some("Let _x_ be a new `A` object."));
        assert_eq!(first("dom-ax-b").as_deref(), Some("Let _x_ be a new `AX` object."));
    }

    /// spec 020 FR1: “Their deserialization steps … are:” with its list, inside of the list of the serialization steps, is another algorithm.
    #[test]
    fn another_algorithm_in_a_list_is_its_own() {
        let page = page(
            "<h2 id=s>Structured</h2><p>The serialization steps for <code>X</code>, given <var>v</var> and <var>s</var>, are:</p>             <ol><li>If <var>v</var> is 1, return.<li>Otherwise:<ol><li>Set <var>s</var>.[[A]] to <var>v</var>.</ol><p>Their deserialization steps, given <var>s</var> and <var>v</var>, are:</p>             <ol><li>Set <var>v</var> to <var>s</var>.[[A]].</ol></ol>",
        );
        let page = Standard::of(page.expect("a page"));
        let mut found: Vec<(&str, String, usize)> = page
            .lists()
            .iter()
            .map(|listed| {
                (listed.id.as_str(), listed.algorithm.intro.to_string(), listed.algorithm.steps.len())
            })
            .collect();
        found.sort();
        let intros = [
            "The serialization steps for `X`, given _v_ and _s_, are:",
            "Their deserialization steps, given _s_ and _v_, are:",
        ];
        assert_eq!(found, [("s/1", intros[0].to_string(), 2), ("s/2", intros[1].to_string(), 1)]);
        // Steps that only call others stay where they are.
        let mut own = steps_of_items(&["Run these steps:", "Their size is 1."]);
        assert!(other_algorithms(&mut own).is_empty());
        assert_eq!(own.len(), 2);
    }

    fn steps_of_items(lines: &[&str]) -> Vec<Step> {
        let inner = Step { label: None, text: "Return.".into(), body: vec![] };
        lines
            .iter()
            .map(|line| Step { label: None, text: (*line).into(), body: vec![inner.clone()] })
            .collect()
    }

    /// spec 020 FR1: a step that others jump to has its name as its label, however the text marks it, and one with a colon that nobody jumps
    /// to stays as it is.
    #[test]
    fn steps_that_others_jump_to_have_labels() {
        let page = page(
            "<p>To <dfn id=x>do it</dfn>:<ol><li><p><i>Loop</i>: If <var>x</var> is null, then jump to the step labeled <i>end</i>.\
             <li><p>Note this: go on.<li><p>If it is 1, then return to the step labeled <i>loop</i> above.\
             <li><p><i>End</i>:<ol><li><p>Return it.</ol></ol>",
        );
        let page = Standard::of(page.expect("a page"));
        let mut out = String::new();
        show(&page.lists()[0].algorithm.steps, 0, &mut out);
        let expected = "[loop] If _x_ is null, then jump to the step labeled end.\nNote this: go on.\nIf it is 1, then return to the step labeled loop above.\n[end] Return it.\n";
        assert_eq!(out, expected);
        for (text, found) in [
            ("skip to the step below labeled _Fraction loop_ and go on", Some("fraction loop")),
            ("continue with the steps labeled *property loop*", Some("property loop")),
            ("jump down to the failed with elements step below", Some("failed with elements")),
            ("Otherwise, jump back to the process candidate step.", Some("process candidate")),
            ("Jump back to the find next candidate step above.", Some("find next candidate")),
            ("jump to the next step", None),
            ("Jump to the appropriate set of steps from this list", None),
            ("return to the first step of these", None),
            ("the step labeled *x* is where it is", None),
            ("return the step labeled *x*", None),
        ] {
            assert_eq!(jump(text).map(|(.., label)| label).as_deref(), found, "{text}");
        }
    }

    /// spec 020 FR1: the steps of a case that others jump to have their labels too, when the cases are the algorithm itself (HTML §13.2.6.4.7).
    #[test]
    fn a_step_in_a_case_has_its_label() {
        let page = page(
            "<p>When the <dfn id=x>rules</dfn> apply, the user agent must handle the token as follows:</p><dl class=switch><dt>A start tag\
             <dd><ol><li><p>If <var>x</var> is null, then jump to the step labeled <i>done</i> below.<li><p><i>Done</i>: Return.</ol></dl>",
        );
        let page = Standard::of(page.expect("a page"));
        let mut out = String::new();
        show(&page.lists()[0].algorithm.steps, 0, &mut out);
        assert!(out.contains("  [done] Return.\n"), "{out}");
    }

    /// spec 020 FR1: in a case each paragraph is a step, also the one behind the list of a condition (HTML §13.2.6.4.7, a start tag `input`); in an item of a list such a paragraph is under the condition.
    #[test]
    fn a_paragraph_of_a_case_stands_for_itself() {
        let shown = |text: &str| {
            let page = Standard::of(page(text).expect("a page"));
            let mut out = String::new();
            show(&page.lists()[0].algorithm.steps, 0, &mut out);
            out
        };
        let condition = "<p>If <var>x</var> is null:</p><ol><li><p>Return 1.</ol><p>Go on.</p>";
        let case = shown(&format!(
            "<p>When the <dfn id=x>rules</dfn> apply, the user agent must handle the token as follows:</p><dl class=switch><dt>A start tag<dd>{condition}</dl>"
        ));
        assert!(case.contains("\n  If _x_ is null:\n    Return 1.\n  Go on.\n"), "{case}");
        let item = shown(&format!("<p>To <dfn id=x>do it</dfn>:</p><ol><li>{condition}</ol>"));
        assert!(item.contains("If _x_ is null:\n  Return 1.\n  Go on.\n"), "{item}");
    }

    /// spec 020 FR1: “⌛” in front of a step is no part of what it says, and its label comes behind it. A step that others name by all of its words has them
    /// as its label.
    #[test]
    fn a_mark_of_a_synchronous_section_is_no_word() {
        let page = page(
            "<p>To <dfn id=x>do it</dfn>:<ol><li><p>⌛ <i>Loop</i>: If <var>x</var> is null, then jump back to the loop step above.\
             <li><p>Let <var>r</var> be the rest of this algorithm starting with the step labeled <i>Let mode be remote</i>.\
             <li><p>⌛ Let <var>mode</var> be <i>remote</i>.<li><p>⌛ For each <var>x</var> of <var>xs</var>: return.</ol>",
        );
        let page = Standard::of(page.expect("a page"));
        let mut out = String::new();
        show(&page.lists()[0].algorithm.steps, 0, &mut out);
        let expected = "[loop] If _x_ is null, then jump back to the loop step above.\n\
                        Let _r_ be the rest of this algorithm starting with the step labeled Let mode be remote.\n\
                        [let mode be remote] Let _mode_ be remote.\nFor each _x_ of _xs_:\n  Return.\n";
        assert_eq!(out, expected);
    }

    /// spec 020 FR1: a line ends as the WHATWG's texts end one, however its own text does. A value, an item and what goes on in another
    /// line keep their end, and words about steps that belong to the condition stay.
    #[test]
    fn lines_end_in_one_way() {
        for (line, plain) in [
            ("Return _x_", "Return _x_."),
            ("Return _x_.", "Return _x_."),
            ("If _x_ is null, then run the following steps:", "If _x_ is null:"),
            ("If _x_ is null, run these sub-steps:", "If _x_ is null:"),
            ("Otherwise, perform the following steps:", "Otherwise:"),
            ("Otherwise::", "Otherwise:"),
            ("For each _x_ of _xs_, run the following substeps:", "For each _x_ of _xs_:"),
            ("If the user agent wants to run these steps:", "If the user agent wants to run these steps:"),
            ("Queue a task to run the following steps:", "Queue a task to run the following steps:"),
            ("_changedList_", "_changedList_"),
            ("If any of these are true: • _x_ is null; or", "If any of these are true: • _x_ is null; or"),
            ("Do it. (This asks nobody.)", "Do it. (This asks nobody.)"),
            ("Switch on _x_: ↪", "Switch on _x_: ↪"),
        ] {
            assert_eq!(&*plain_end(&line.into()), plain, "{line}");
        }
    }

    /// spec 020 FR1: a row of a table has a cell for each column, also where one spans several rows or columns, and says which cells are
    /// headings and which are empty.
    #[test]
    fn a_table_has_a_cell_for_each_column() {
        let html = "<table><thead><tr><th>Name<th>Labels<tbody><tr><th colspan=2>The Encoding<tr><td rowspan=2>UTF-8<td>a<tr><td>b\
                    <tr><td colspan=2>c<tr><td><td>d</table>";
        let shown: Vec<String> =
            rows(&page(html).expect("the page reads")).iter().map(ToString::to_string).collect();
        assert_eq!(shown, ["‖ Name ‖ Labels ‖", "| UTF-8 | a |", "| UTF-8 | b |", "| c | c |", "| ∅ | d |"]);
    }

    /// spec 020 FR1, spec 004 FR25: a cell has all that stands in it, with the points of its lists and what follows them, and a heading that goes on
    /// in the next row is in that row.
    #[test]
    fn a_cell_has_the_lists_in_it() {
        let html = "<table><tr><th rowspan=2>Name<th>Says<tr><th>Again<tr><td>a<td>It is rejected if the time <ol><li>is negative or <li>is late,</ol> with \
                    <pre>x = 1</pre><dl><dt>Then<dd>go.</dl></table>";
        let shown: Vec<String> =
            rows(&page(html).expect("the page reads")).iter().map(ToString::to_string).collect();
        assert_eq!(
            shown,
            [
                "‖ Name ‖ Says ‖",
                "‖ Name ‖ Again ‖",
                "| a | It is rejected if the time • is negative or • is late, with `x = 1` ↪ Then go. |"
            ]
        );
    }

    /// spec 020 FR1, spec 004 FR25: a step has the words of a quotation and of a block of code in it. A figure, an aside and an open question in a
    /// step or in a table are units of their own, with the lists that they have. No word is lost.
    #[test]
    fn a_step_has_what_is_in_it() {
        let page = page(
            "<p>To <dfn id=x>do it</dfn>:<ol><li><p>Return the value of:<blockquote><p>1 plus <var>y</var></p></blockquote>\
             <li><p>Append:<pre>a(<var>y</var>)</pre><figure><figcaption>What <ol><li>Return shows.</ol></figcaption></figure>\
             <li><p>If any is true:<ul><li>it is null<li>it is one</ul><p>then run the following steps:<ol><li><p>Jump to the step labeled <i>End</i>.</ol>\
             <li><p><i>End</i>:<ol><li><p>Return.</ol></ol><table><tr><td>One<p class=issue>Is it?</table>",
        );
        let page = Standard::of(page.expect("a page"));
        let mut out = String::new();
        show(&page.lists()[0].algorithm.steps, 0, &mut out);
        let expected = "Return the value of: 1 plus _y_.\nAppend: `a(_y_)`\nIf any is true: • it is null • it is one:\n  Jump to the step labeled End.\n[end] Return.\n";
        assert_eq!(out, expected);
        assert_eq!(page.lists().len(), 1);
        let others: Vec<String> = page.others().iter().map(|other| other.text.to_string()).collect();
        assert_eq!(others, ["To do it:", "What", "Return shows.", "| One |", "Is it?"]);
        assert_eq!(page.lost(), vec![]);
    }

    /// spec 004 FR25, spec 003 FR14: a unit under a heading without an id is named by the number of the heading. In a text with such numbers no unit has words of a
    /// heading in its name.
    #[test]
    fn a_heading_without_an_id_is_called_by_its_number() {
        let headings = [
            "1.1.1 Hats in the Wind",
            "2 Caps",
            "A.1 Lids",
            "Appendix B: Boxes",
            "UCA 18.0.0 from 17",
            "A hat",
            "3D hats",
            "<i>Status</i>",
        ];
        let text: String =
            headings.iter().map(|words| format!("<h2>{words}</h2><p>It has one.</p>")).collect();
        let page =
            Standard::of(page(&format!("<h2 id=own>7 Own</h2><p>It has one.</p>{text}")).expect("a page"));
        let called: Vec<String> = page.others().iter().map(|other| other.heading.clone()).collect();
        assert_eq!(
            called,
            ["own", "1.1.1", "2", "a.1", "appendix-b", "heading-6", "heading-7", "heading-8", "heading-9"]
        );
        assert_eq!(page.numbers()["1.1.1"], "1.1.1");
        let without = Standard::parse("<h2>A hat</h2><p>It has one.</p>").expect("a page");
        assert_eq!(without.others()[0].heading, "a-hat");
        // Where a number is the exception, the anchors are the names, the last one of a heading. An id is a name but for one that is a whole phrase.
        let many: String = (0..12)
            .map(|n| format!("<h2><a name=Hat_{n}></a><a name=Cap_{n} href=x>Cap</a></h2><p>It has one.</p>"))
            .collect();
        let text = format!(
            "{many}<h2>1. Lids</h2><p>It has one.</p><h2>Boxes</h2><p>It has one.</p><h2 id=a-hat><a name=Hat>Hats</a></h2><p>It has one.</p>\
             <h2 id=a-hat-that-is-worn-in-the-rain><a name=Rain_Hat>Hats</a></h2><p>It has one.</p>"
        );
        let page = Standard::parse(&text).expect("a page");
        let called: Vec<String> = page.others().iter().map(|other| other.heading.clone()).collect();
        assert_eq!(
            (called[0].as_str(), &called[11..]),
            ("Cap_0", &["Cap_11", "1", "heading-14", "a-hat", "Rain_Hat"].map(str::to_string)[..])
        );
    }

    /// spec 004 FR25: the symbols of a grammar are words of the sentence that they stand in, as Web IDL has them, and do not end it.
    #[test]
    fn a_sentence_has_the_symbols_of_a_grammar_in_it() {
        let text = "<h2 id=s>Names</h2><p>It is an <emu-t class=regex><a href=#prod-identifier>identifier</a></emu-t> token after the \
            <emu-t>interface</emu-t> keyword of an <emu-nt>InterfaceRest</emu-nt>.</p>";
        let page = Standard::of(page(text).expect("a page"));
        let said: Vec<String> = page.others().iter().map(|other| other.text.to_string()).collect();
        assert_eq!(
            said,
            ["It is an |identifier| token after the `interface` keyword of an |InterfaceRest|."]
        );
        assert_eq!(page.lost(), vec![]);
    }

    /// spec 020 FR1: a String value is the same with its code marked up, or with the marks as they are written in a source.
    #[test]
    fn a_string_has_no_marks_of_code() {
        for text in ["\"<code>a</code>\"", "\"`a`\"", "\"a\""] {
            let page =
                Standard::parse(&format!("<p>It is <dfn id=a>a</dfn>: {text}.")).expect("the page reads");
            assert_eq!(page.paragraph("a").expect("it is there"), "It is a: *\"a\"*.");
        }
    }

    /// spec 020 FR1: what a definition in a list of terms says is in the description behind it, which several terms can have together.
    #[test]
    fn a_term_has_the_words_of_its_description() {
        let page = Standard::parse(
            "<dl><dt><dfn id=a>SVG elements</dfn></dt> <dd>Any element in the SVG namespace.</dd><dt><dfn id=b>one</dfn><dt><dfn id=c>another</dfn>\
             <dd class=note><p>Why.</p></dd><dd><p>It is this.</p><p>And that.</p></dd><dd>No more.</dd><dt><dfn id=d>last</dfn></dt></dl>",
        );
        let page = page.expect("the page reads");
        let text = |id: &str| page.paragraph(id).expect("it is there").to_string();
        assert_eq!(text("a"), "SVG elements | Any element in the SVG namespace.");
        assert_eq!(
            (text("b"), text("c")),
            ("one | It is this. And that.".into(), "another | It is this. And that.".into())
        );
        assert_eq!(text("d"), "last");
    }

    /// spec 020 FR1: a heading names the steps that follow it, and not those of another heading in the same section. A heading
    /// without steps names none.
    #[test]
    fn a_heading_names_the_steps_after_it() {
        let page = Standard::parse(
            "<section><h2 id=a><span class=secno>1. </span>First</h2><p>Given x:<ol><li>Return 1.</ol>\
             <h3 id=b>Second</h3><div class=algorithm>Given y:<ol><li>Return 2.</ol></div>\
             <h3 id=c>Third</h3><p>It has no steps.<h3 id=d>Fourth</h3><ol><li>Return 4.</ol></section>\
             <section id=e><div class=header-wrapper><h2 id=f>Fifth</h2><a href=#e></a></div><ol><li>Return 5.</ol></section>",
        )
        .expect("the page reads");
        let steps = |id: &str| page.algorithm(id).map(|found| (found.intro, found.steps[0].text.clone()));
        for (id, intro, step) in [
            ("a", "Given x:", "Return 1."),
            ("b", "Given y:", "Return 2."),
            ("d", "Fourth", "Return 4."),
            ("f", "Fifth", "Return 5."),
        ] {
            assert_eq!(steps(id).expect(id), (intro.into(), step.into()));
        }
        assert!(steps("c").is_err());
    }

    /// spec 020 FR1: a page of either tool gives the same steps: end tags can be left out, and notes are
    /// not steps.
    #[test]
    fn steps_of_a_page() {
        let bikeshed = r##"
   <div class="algorithm">
    <p>To <dfn id="invoke">invoke</dfn>, given <var>path item</var>:

</p>
    <ol>
     <li>
      <p>Set <var>event</var>’s <a href="#flag">dispatch flag</a>.

 </p>
      <p class="note" role="note">Not a step.</p>
     <li>
      <p>If <var>phase</var> is "<code>capturing</code>" <a href="#biblio-html" title="HTML">[HTML]</a>, then:

  </p>
      <ol>
       <li>
        <p>Return.
      </p>
      </ol>
     <li>
      <p>For each <var>x</var> of <var>xs</var>: append <var>x</var> to <var>ys</var>.
    </p>
    </ol>
   </div>"##;
        let wattsi = r##"
  <p>To <dfn id=invoke>invoke</dfn>, given <var>path item</var>:</p>

  <ol><li><p>Set <var>event</var>'s <a href=#flag id=a:b>dispatch flag</a>.</p>
   <p class=note>Not a step.</p>
   <li>
    <p>If <var>phase</var> is "<code>capturing</code>" <a href=#refsHTML>[HTML]</a>, then:</p>

    <ol><li><p>Return.</ol>
   <li><p>For each <var>x</var> of <var>xs</var>: append <var>x</var> to <var>ys</var>.</ol>"##;
        let expected = "Set _event_'s dispatch flag.\nIf _phase_ is *\"capturing\"*, then:\n  Return.\n\
                        For each _x_ of _xs_:\n  Append _x_ to _ys_.\n";
        for text in [bikeshed, wattsi] {
            let algorithm = Standard::parse(text).unwrap().algorithm("invoke").unwrap();
            assert_eq!(algorithm.intro, "To invoke, given _pathItem_:");
            let mut shown = String::new();
            show(&algorithm.steps, 0, &mut shown);
            assert_eq!(shown, expected);
        }
    }

    /// spec 020 FR1: a heading can name an algorithm. Its steps are the first list of the section, and its number is
    /// not part of its name.
    #[test]
    fn a_heading_names_an_algorithm() {
        let text = r##"
   <section id="press"><div class="header-wrapper"><h4><bdi class="secno">11.2.12 </bdi><dfn id="dfn-press">handle a press</dfn></h4><a class="self-link" href="#press"></a></div>
    <div class="warning"><p>To be revised.</p></div>
    <ol class="algorithm">
     <li>Let <var>target</var> be the <a href="#hit">hit test</a>
        <div class="note"><p>Not a step.</p></div>
     </li>
     <li>If <var>target</var> is null, then
        <ol><li>Return</li></ol>
     </li>
    </ol>
   </section>
   <section id="none"><h4><dfn id="dfn-none">nothing</dfn></h4><section><ol><li>Another section's</li></ol></section></section>"##;
        let page = Standard::parse(text).unwrap();
        let algorithm = page.algorithm("dfn-press").unwrap();
        assert_eq!(algorithm.intro, "handle a press");
        let mut shown = String::new();
        show(&algorithm.steps, 0, &mut shown);
        assert_eq!(shown, "Let _target_ be the hit test.\nIf _target_ is null, then\n  Return.\n");
        assert!(page.algorithm("dfn-none").is_err());
    }

    /// spec 020 FR1: the items of an unordered list are part of the step above them.
    #[test]
    fn bullets_belong_to_their_step() {
        let text = "<p>To <dfn id=a>a</dfn>:<ol><li><p>If any are true:</p><ul><li><p><var>x</var> is null;</p>\
                    <li>y,</ul><p>then return.</ol>";
        let algorithm = Standard::parse(text).unwrap().algorithm("a").unwrap();
        assert_eq!(algorithm.steps[0].text, "If any are true: • _x_ is null; • y, then return.");
    }

    /// spec 020 FR1: of a step that says something for each of two methods with one list, each has the sentence that is for it (HTML §4.12.5.1.10).
    #[test]
    fn a_sentence_for_one_method_is_not_the_others() {
        let page = page(
            "<p>The <dfn data-dfn-for=T data-dfn-type=method id=f><code>fillText()</code></dfn> and \
             <dfn data-dfn-for=T data-dfn-type=method id=s><code>strokeText()</code></dfn> methods, when invoked, must run the following steps:\
             <ol><li>Do it.<li>Paint the shapes. For <code>fillText()</code>, fill them, e.g. with red. For <code>strokeText()</code>, stroke them.\
             <li>For <code>fillText()</code>, return.</ol>",
        );
        let page = Standard::of(page.expect("a page"));
        let steps = |id: &str| -> Vec<String> {
            let one = page.lists().iter().find(|listed| listed.id == id).expect("each method has the list");
            one.algorithm.steps.iter().map(|step| step.text.to_string()).collect()
        };
        assert_eq!(
            steps("f"),
            [
                "Do it.",
                "Paint the shapes. For `fillText()`, fill them, e.g. with red.",
                "For `fillText()`, return."
            ]
        );
        // A step with a sentence for the other one only stays: whoever reads it says what it is.
        assert_eq!(
            steps("s"),
            ["Do it.", "Paint the shapes. For `strokeText()`, stroke them.", "For `fillText()`, return."]
        );
    }
}
