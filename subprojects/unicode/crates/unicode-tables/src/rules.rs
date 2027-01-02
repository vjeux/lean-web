//! The rules of UAX #14, read from the formulas in the annex of each version (spec 061 FR4, FR7). A formula that this cannot read is an error, and so are the sentences beside the formulas that `Unicode/Segmentation/` transcribes by
//! hand, when they are others than they were.

use std::iter::Peekable;
use std::vec::IntoIter;

use anyhow::{Context as _, Result, bail, ensure};
use units::marks::number_of;

use crate::data::Data;
use crate::names::{constructor, lines};

/// Characters, by what a rule says of them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Set {
    /// `ALL`.
    Any,
    /// A value of a property by the names that the rule has: `("lb", "BK")`.
    Value(&'static str, String),
    /// `\p{Extended_Pictographic}`.
    Pictographic,
    /// One character, `[◌]`.
    Point(char),
    Not(Box<Set>),
    And(Box<Set>, Box<Set>),
    Or(Vec<Set>),
}

/// A part of one side of a rule.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Part {
    One(Set),
    /// `( sot | [^$EastAsian] )`.
    OneOrEnd(Set),
    /// `sot` or `eot`.
    End,
    /// `SP*`.
    Many(Set),
    /// `(RI RI)*`.
    Pairs(Set),
}

/// The sign between the sides.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sign {
    /// `×`
    No,
    /// `÷`
    Yes,
    /// `!`
    Mandatory,
}

/// A rule, with each side in the order of the text.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rule {
    pub name: String,
    pub left: Vec<Part>,
    pub sign: Sign,
    pub right: Vec<Part>,
}

/// LB9 and LB10: which characters the rules behind it don't see, behind which ones they see them, and what such a one is taken for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ignore {
    pub name: String,
    pub what: Set,
    pub except: Set,
    pub taken_for: u32,
}

/// The rules of one version: those of §6.1 in front of `ignore` and behind it, and those of §6.2.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rules {
    pub first: Vec<Rule>,
    pub ignore: Ignore,
    pub second: Vec<Rule>,
    pub others: Vec<Rule>,
}

/// What no formula says, and a hand has transcribed: what X isn't in LB9 (§6.1/prose-35), the table of LB1 (§6.1/table-1), and what `$EastAsian` is (§6/requirement-1). Of each how it begins and ends here, for its words may not be here,
/// and the number of all that stands between.
const WORDS: [(&str, &str, u64); 3] = [
    ("where X is any", " ZW.", 0x642F_FEAC_BC61_EC41),
    ("Resolved Original", "CJ Any", 0xCD67_ECEA_6654_24CE),
    ("The symbol $EastAsian", "Width.", 0xA68D_5CBB_4527_4F72),
];

/// The formulas without a sign, each with its rule and the number of its words: LB9, LB10, and the form of numbers in LB24, for which LB25 has the rules.
const WITHOUT_SIGN: [(&str, u64); 3] =
    [("LB9", 0x8FBC_4B11_7ABE_97C4), ("LB10", 0x0309_2FDC_08AB_8049), ("LB24", 0x4A67_AFEF_DCDC_4C4D)];

/// The text of some HTML, with one space between its words, and one between two cells of a table.
fn plain(html: &str) -> String {
    let mut text = String::new();
    let mut parts = html.split('<');
    text.push_str(parts.next().unwrap_or_default());
    for part in parts {
        let (tag, after) = part.split_once('>').unwrap_or((part, ""));
        if tag.starts_with("/t") {
            text.push(' ');
        }
        text.push_str(after);
    }
    for (entity, c) in [("&nbsp;", " "), ("&lt;", "<"), ("&gt;", ">"), ("&amp;", "&")] {
        text = text.replace(entity, c);
    }
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// Every piece of some HTML from a tag that begins so to one that closes it.
fn pieces<'a>(html: &'a str, open: &str, close: &str) -> Vec<&'a str> {
    let mut found = Vec::new();
    let mut rest = html;
    while let Some(start) = rest.find(open) {
        let own = &rest[start..];
        let Some(end) = own.find(close) else { break };
        found.push(&own[..end]);
        rest = &own[end + close.len()..];
    }
    found
}

/// Without comments, which hide older rules.
fn without_comments(html: &str) -> String {
    let mut parts = html.split("<!--");
    let mut out = parts.next().unwrap_or_default().to_string();
    for part in parts {
        out.push_str(part.split_once("-->").map_or("", |(_, rest)| rest));
    }
    out
}

/// The name in `<a name="LB15a" …>`, if there is one of these letters and a digit.
fn anchor(html: &str, letters: &str) -> Option<String> {
    let start = html.find(&format!("name=\"{letters}"))? + "name=\"".len();
    let name = html[start..].split('"').next()?;
    name[letters.len()..].starts_with(|c: char| c.is_ascii_digit()).then(|| name.to_string())
}

/// The rules of an annex: each is a paragraph with its name, and the paragraphs in the middle behind it are its formulas.
pub fn read(html: &str) -> Result<Rules> {
    let html = without_comments(html);
    let text = plain(&html);
    for (first, last, number) in WORDS {
        let own = text.split_once(first).map_or("", |(_, rest)| rest);
        let own = own.find(last).map_or("", |end| &own[..end]);
        ensure!(number_of(own) == number, "what stands behind “{first}” has the number {}", number_of(own));
    }
    let start = html.find("name=\"LB1\"").context("it has no LB1")?;
    let html = &html[start..];
    let html = &html[..html.find("<h2").context("nothing stands behind its rules")?];
    let tailorable = html.find("name=\"TailorableBreakingRules\"").context("it has no §6.2")?;
    let (mut first, mut second, mut others) = (Vec::new(), Vec::new(), Vec::new());
    let mut name = "LB1".to_string();
    let mut without: Vec<(String, String)> = Vec::new();
    let paragraphs = |html: &'_ str, is_fixed: bool| -> Vec<(bool, String)> {
        pieces(html, "<p", "</p>").into_iter().map(|own| (is_fixed, own.to_string())).collect()
    };
    let (fixed, behind) = html.split_at(tailorable);
    for (is_fixed, paragraph) in paragraphs(fixed, true).into_iter().chain(paragraphs(behind, false)) {
        let paragraph = &paragraph[..];
        name = anchor(paragraph, "LB").unwrap_or(name);
        if !paragraph.split('>').next().unwrap_or_default().contains("text-align:center") {
            continue;
        }
        let formula = plain(paragraph);
        let signs = ['×', '÷', '!'];
        let Some((left, right)) = formula.split_once(signs) else {
            without.push((name.clone(), formula));
            continue;
        };
        ensure!(!right.contains(signs), "{name}: `{formula}` has two signs");
        let sign = match &formula[left.len()..formula.len() - right.len()] {
            "×" => Sign::No,
            "÷" => Sign::Yes,
            _ => Sign::Mandatory,
        };
        let side = |side: &str| parse(side).with_context(|| format!("{name}: `{formula}`"));
        let rule = Rule { left: side(left)?, sign, right: side(right)?, name: name.clone() };
        match (is_fixed, without.is_empty()) {
            (true, true) => first.push(rule),
            (true, false) => second.push(rule),
            (false, _) => others.push(rule),
        }
    }
    let given: Vec<(&str, u64)> = without.iter().map(|(name, text)| (&name[..], number_of(text))).collect();
    ensure!(given == WITHOUT_SIGN, "the formulas without a sign are {given:?}");
    let ends = [&first, &second, &others].map(|own: &Vec<Rule>| {
        own.first().zip(own.last()).map(|(one, other)| (&one.name[..], &other.name[..]))
    });
    ensure!(
        ends == [Some(("LB2", "LB8a")), Some(("LB11", "LB12")), Some(("LB12a", "LB31"))],
        "the rules go from {ends:?}"
    );
    let [Part::One(what), Part::One(except)] = &parse("(CM | ZWJ) (BK | CR | LF | NL | SP | ZW)")?[..] else {
        bail!("two sets")
    };
    let ignore = Ignore { name: "LB9".into(), what: what.clone(), except: except.clone(), taken_for: 0x41 };
    Ok(Rules { first, ignore, second, others })
}

/// The tokens of a formula: names, `\p{…}`, and signs.
fn tokens(text: &str) -> Result<Vec<String>> {
    let mut found = Vec::new();
    let mut rest = text.trim_start();
    while let Some(c) = rest.chars().next() {
        let is_name = |c: char| c.is_alphanumeric() || c == '_';
        let length = match c {
            '\\' => rest.find('}').context("a `\\p{` that does not end")? + 1,
            '$' => 1 + rest[1..].find(|c| !is_name(c)).unwrap_or(rest.len() - 1),
            _ if is_name(c) => rest.find(|c| !is_name(c)).unwrap_or(rest.len()),
            '(' | ')' | '[' | ']' | '|' | '*' | '^' | '&' | '-' | '◌' => c.len_utf8(),
            _ => bail!("a rule with `{c}`"),
        };
        found.push(rest[..length].to_string());
        rest = rest[length..].trim_start();
    }
    Ok(found)
}

struct Parser {
    tokens: Peekable<IntoIter<String>>,
}

/// One side of a rule.
fn parse(text: &str) -> Result<Vec<Part>> {
    let mut parser = Parser { tokens: tokens(text)?.into_iter().peekable() };
    let mut parts = Vec::new();
    while parser.tokens.peek().is_some() {
        parts.push(parser.part()?);
    }
    Ok(parts)
}

/// What stands between two parentheses, or alone.
struct Group {
    /// Whether the end of the text is one of the alternatives, or all there is.
    has_end: bool,
    /// Characters one behind the other.
    sets: Vec<Set>,
}

impl Parser {
    fn is_next(&mut self, token: &str) -> bool {
        self.tokens.next_if(|next| next == token).is_some()
    }

    fn is_end(&mut self) -> bool {
        self.is_next("sot") || self.is_next("eot")
    }

    fn part(&mut self) -> Result<Part> {
        let Group { has_end, sets } = self.group()?;
        Ok(match (has_end, &sets[..], self.is_next("*")) {
            (true, [], false) => Part::End,
            (true, [set], false) => Part::OneOrEnd(set.clone()),
            (false, [set], false) => Part::One(set.clone()),
            (false, [set], true) => Part::Many(set.clone()),
            (false, [one, other], true) if one == other => Part::Pairs(one.clone()),
            _ => bail!("a part of a kind that no rule had: {sets:?}"),
        })
    }

    /// A set or an end of the text; or in parentheses alternatives, each of them one of these, or several sets one behind the other.
    fn group(&mut self) -> Result<Group> {
        if !self.is_next("(") {
            return Ok(match self.is_end() {
                true => Group { has_end: true, sets: Vec::new() },
                false => Group { has_end: false, sets: vec![self.set()?] },
            });
        }
        let (mut has_end, mut is_choice) = (false, false);
        let mut alternatives: Vec<Set> = Vec::new();
        let mut own: Vec<Set> = Vec::new();
        while !self.is_next(")") {
            if self.is_next("|") {
                is_choice = true;
                alternatives.append(&mut own);
            } else if self.is_end() {
                has_end = true;
            } else {
                own.push(self.set()?);
                ensure!(own.len() == 1 || !(is_choice || has_end), "a sequence as an alternative");
            }
            ensure!(
                own.len() <= 1 || self.tokens.peek().is_none_or(|next| next != "|"),
                "a sequence as an alternative"
            );
        }
        if is_choice {
            alternatives.append(&mut own);
            own = vec![one_of(alternatives)?];
        }
        Ok(Group { has_end, sets: own })
    }

    fn set(&mut self) -> Result<Set> {
        let token = self.tokens.next().context("a set is missing")?;
        if token == "[" { self.brackets() } else { atom(&token) }
    }

    /// `[^SP HY]` and `[\p{Pi}&QU]`: characters that stand next to each other are any of them, and `&` and `-` are for two sets.
    fn brackets(&mut self) -> Result<Set> {
        let is_not = self.is_next("^");
        let mut all: Vec<Set> = Vec::new();
        while !self.is_next("]") {
            let token = self.tokens.next().context("a `[` that does not end")?;
            if !matches!(&token[..], "&" | "-") {
                all.push(atom(&token)?);
                continue;
            }
            ensure!(all.len() == 1 && !is_not, "`{token}` between more than two sets");
            let other = atom(&self.tokens.next().context("a `[` that does not end")?)?;
            let other = if token == "-" { Set::Not(Box::new(other)) } else { other };
            all = vec![Set::And(Box::new(all.remove(0)), Box::new(other))];
        }
        let own = one_of(all)?;
        Ok(if is_not { Set::Not(Box::new(own)) } else { own })
    }
}

fn atom(token: &str) -> Result<Set> {
    let own = token.strip_prefix("\\p{").and_then(|rest| rest.strip_suffix('}'));
    Ok(match (token, own) {
        ("ALL", _) => Set::Any,
        ("◌", _) => Set::Point('◌'),
        ("$EastAsian", _) => one_of(["F", "W", "H"].map(|width| Set::Value("ea", width.to_string())).into())?,
        (_, Some("Extended_Pictographic")) => Set::Pictographic,
        // A category alone, as `\p{Pi}`.
        (_, Some(own)) if own.len() == 2 => Set::Value("gc", own.to_string()),
        (_, None) if token.starts_with(|c: char| c.is_ascii_alphanumeric()) => {
            Set::Value("lb", token.to_string())
        }
        _ => bail!("`{token}`, which no rule had"),
    })
}

fn one_of(mut sets: Vec<Set>) -> Result<Set> {
    ensure!(!sets.is_empty(), "a choice of nothing");
    Ok(if sets.len() == 1 { sets.remove(0) } else { Set::Or(sets) })
}

/// How rules are written in Lean, with the values of a version.
struct Writer<'a>(&'a Data);

impl Writer<'_> {
    fn set(&self, set: &Set) -> Result<String> {
        Ok(match set {
            Set::Any => ".any".to_string(),
            Set::Value(property, name) => {
                let value = &self.0.values[*property][self.0.value(property, name)? as usize];
                let field = match *property {
                    "lb" => "lineBreak",
                    "ea" => "eastAsianWidth",
                    _ => "generalCategory",
                };
                format!("(.{field} .{})", constructor(property, value))
            }
            Set::Pictographic => ".pictographic".to_string(),
            Set::Point(c) => format!("(.point {:#x})", u32::from(*c)),
            Set::Not(set) => format!("(.not {})", self.set(set)?),
            Set::And(one, other) => format!("(.and {} {})", self.set(one)?, self.set(other)?),
            Set::Or(sets) => {
                let mut sets = sets.iter().rev().map(|set| self.set(set));
                let last = sets.next().context("a choice of nothing")??;
                sets.try_fold(last, |rest, set| Ok::<_, anyhow::Error>(format!("(.or {} {rest})", set?)))?
            }
        })
    }

    fn part(&self, part: &Part) -> Result<String> {
        let (kind, set) = match part {
            Part::End => return Ok(".atEnd".to_string()),
            Part::One(set) => ("one", set),
            Part::OneOrEnd(set) => ("oneOrEnd", set),
            Part::Many(set) => ("many", set),
            Part::Pairs(set) => ("pairs", set),
        };
        Ok(format!(".{kind} {}", self.set(set)?))
    }

    /// `⟨"LB5", [.one (.lineBreak .CR)], .no, [.one (.lineBreak .LF)]⟩`: what stands in front of the place goes from there on, so that its last part is the first one.
    fn rule(&self, rule: &Rule) -> Result<String> {
        let side = |parts: &mut dyn Iterator<Item = &Part>| -> Result<String> {
            Ok(parts.map(|part| self.part(part)).collect::<Result<Vec<_>>>()?.join(", "))
        };
        let says = match rule.sign {
            Sign::No => "no",
            Sign::Yes => "allowed",
            Sign::Mandatory => "mandatory",
        };
        let (left, right) = (side(&mut rule.left.iter().rev())?, side(&mut rule.right.iter())?);
        Ok(format!("⟨{:?}, [{left}], .{says}, [{right}]⟩", rule.name))
    }
}

/// Definitions in the order in which they are needed: what several versions have alike is there once.
#[derive(Default)]
pub struct Definitions {
    /// The name of each with its type and its term.
    known: Vec<(String, &'static str, String)>,
    /// The text of all.
    pub body: String,
}

impl Definitions {
    /// The name of a definition with this term: `name`, or with the version behind it where another one has that name.
    fn define(&mut self, name: &str, version: &str, kind: &'static str, about: &str, term: String) -> String {
        let of_version = format!("{name}_{}", version.replace('.', "_"));
        let is_one = |own: &str| own == name || own.starts_with(&format!("{name}_")) && own != of_version;
        if let Some((own, ..)) =
            self.known.iter().find(|(own, of, known)| is_one(own) && *of == kind && *known == term)
        {
            return own.clone();
        }
        let name = match self.known.iter().any(|(own, ..)| own == name) {
            true => of_version,
            false => name.to_string(),
        };
        self.body.push_str(&format!("/-- {about} -/\ndef {name} : {kind} := {term}\n\n"));
        self.known.push((name.clone(), kind, term));
        name
    }

    /// The rules of a version, one definition for each formula, `lb15a`, or `lb5_2` for the second one of a rule that has several; and the name of the definition that has them all.
    pub fn rules(&mut self, data: &Data, rules: &Rules) -> Result<String> {
        let writer = Writer(data);
        let mut names = Vec::new();
        for own in [&rules.first, &rules.second, &rules.others] {
            let mut of_list = Vec::new();
            for (i, rule) in own.iter().enumerate() {
                let of_rule = |own: &[Rule]| own.iter().filter(|other| other.name == rule.name).count();
                let (count, place) = (of_rule(own), of_rule(&own[..i]) + 1);
                let (name, about) = match count {
                    1 => (rule.name.to_lowercase(), format!("{}.", rule.name)),
                    _ => (
                        format!("{}_{place}", rule.name.to_lowercase()),
                        format!("{}, formula {place} of {count}.", rule.name),
                    ),
                };
                let term = writer.rule(rule)?;
                of_list.push(self.define(&name, &data.version, "Segmentation.Rule", &about, term));
            }
            names.push(lines(of_list, 4));
        }
        let Ignore { name, what, except, taken_for } = &rules.ignore;
        let term = format!("⟨{name:?}, {}, {}, {taken_for:#x}⟩", writer.set(what)?, writer.set(except)?);
        let (kind, about) = ("Segmentation.Ignore", "LB9, with what LB10 says.");
        let ignore = self.define(&name.to_lowercase(), &data.version, kind, about, term);
        let term = format!(
            "{{\n  first := {}\n  ignore := {ignore}\n  second := {}\n  others := {} }}",
            names[0], names[1], names[2]
        );
        let (kind, about) = ("Segmentation.Rules", "The rules of UAX #14 in their order.");
        Ok(self.define("lineRules", &data.version, kind, about, term))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lb(name: &str) -> Set {
        Set::Value("lb", name.to_string())
    }

    /// spec 061 FR4: each form that a side of a rule has, and none that no rule had.
    #[test]
    fn a_side_is_read() {
        let any = |sets: &[&str]| Set::Or(sets.iter().map(|name| lb(name)).collect());
        assert_eq!(parse("").unwrap(), []);
        assert_eq!(parse("ALL").unwrap(), [Part::One(Set::Any)]);
        assert_eq!(parse("ZW SP*").unwrap(), [Part::One(lb("ZW")), Part::Many(lb("SP"))]);
        assert_eq!(parse("sot").unwrap(), [Part::End]);
        assert_eq!(parse("( CL|CP )").unwrap(), [Part::One(any(&["CL", "CP"]))]);
        assert_eq!(
            parse("( sot | BK | CR ) HY").unwrap(),
            [Part::OneOrEnd(any(&["BK", "CR"])), Part::One(lb("HY"))]
        );
        assert_eq!(
            parse("sot (RI RI)* RI").unwrap(),
            [Part::End, Part::Pairs(lb("RI")), Part::One(lb("RI"))]
        );
        let not = |set: Set| Set::Not(Box::new(set));
        let and = |one: Set, other: Set| Set::And(Box::new(one), Box::new(other));
        let pi = Set::Value("gc", "Pi".to_string());
        assert_eq!(parse("[^SP HY]").unwrap(), [Part::One(not(any(&["SP", "HY"])))]);
        assert_eq!(parse("[ \\p{Pi}&QU ]").unwrap(), [Part::One(and(pi.clone(), lb("QU")))]);
        assert_eq!(parse("[QU-\\p{Pi}]").unwrap(), [Part::One(and(lb("QU"), not(pi)))]);
        assert_eq!(parse("(AK | [◌])").unwrap(), [Part::One(Set::Or(vec![lb("AK"), Set::Point('◌')]))]);
        let east = ["F", "W", "H"].map(|width| Set::Value("ea", width.to_string()));
        assert_eq!(parse("( [^$EastAsian] | eot )").unwrap(), [Part::OneOrEnd(not(Set::Or(east.into())))]);
        for wrong in
            ["(", "[SP", "(RI SP)*", "(AL | RI RI)", "SP?", "sot*", "\\p{Pi", "\\p{lb=SP}", "()", "[]"]
        {
            assert!(parse(wrong).is_err(), "{wrong}");
        }
    }

    /// spec 061 FR4, FR7: what two versions have alike has one definition, and what only one of them has is called by the version where the name is taken.
    #[test]
    fn versions_share_definitions() {
        let mut all = Definitions::default();
        let mut define = |name: &str, version: &str, term: &str| {
            all.define(name, version, "Rule", "a rule.", term.to_string())
        };
        assert_eq!(define("lb5_1", "2.0", "a"), "lb5_1");
        assert_eq!(define("lb5_1", "1.0", "a"), "lb5_1");
        assert_eq!(define("lb5_1", "1.0", "b"), "lb5_1_1_0");
        assert_eq!(define("lb5_2", "1.0", "a"), "lb5_2");
        assert_eq!(all.body.matches("def ").count(), 3);
    }

    /// spec 061 FR4: a comment hides what an older version had, and a name is taken from its anchor.
    #[test]
    fn html_is_read() {
        assert_eq!(without_comments("a<!-- <p>b</p> -->c<!-- d"), "ac");
        assert_eq!(plain("<p>a &amp; <b>b</b>\n c</p><td>d</td><td>e</td>"), "a & b cd e");
        assert_eq!(anchor("<a name=\"LB15a\" href", "LB"), Some("LB15a".to_string()));
        assert_eq!(anchor("<a name=\"LBx\">", "LB"), None);
        assert_eq!(pieces("<p>a</p><p>b</p><p>c", "<p", "</p>"), ["<p>a", "<p>b"]);
    }
}
