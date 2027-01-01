//! One structure in QUIC's notation, as what Lean has of it (`crate::layout`).

use std::borrow::Cow;
use std::collections::BTreeMap;
use std::fmt::Write as _;

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::layouts::{Extent, Field as Drawn, Structure, Value};
use rfc_text::phrases::number;

use super::items::Item;
use super::sentences::{Padding, Says, Sentence};
use super::{ANY_FRAME, CALLED, ENCRYPTED, IN_PARTS, LENGTHS_BY_NAME, PADDING, at, camel, cited};
use crate::layout::{self, Expression, Field, Kind, Layout, Node, On, Role, Shape, Size};
use crate::lean::bracketed;

/// The structures of a namespace, and all frames of a kind, by their names in the text.
pub type Others = BTreeMap<String, Other>;

/// The name in Lean, how many bytes it has when these are always as many, and whether it says where it ends, which is known when it is written.
pub struct Other {
    pub path: String,
    pub bytes: Option<u64>,
    pub shape: Shape,
}

/// The sentences with what stands in the holes of each, by their numbers.
pub type Filled<'a> = Vec<(&'a Sentence, &'a [String])>;

/// A structure of a text, and what is said of its fields.
pub struct Packet<'a> {
    pub text: &'static str,
    pub section: &'a str,
    /// Where it is, as the library says it.
    place: String,
    pub drawn: &'a Structure,
    /// What the text calls it, without the protocol: `HTTP/3 Origin-Entry` is `Origin-Entry`.
    pub called: &'a str,
    /// Its name in Lean.
    pub name: String,
    fields: Vec<Named<'a>>,
}

struct Named<'a> {
    drawn: Cow<'a, Drawn>,
    /// What the sentences call it, and its name in Lean.
    called: String,
    name: String,
    /// What the text says of it in an item with its name, quoted, with the place.
    item: Option<String>,
    said: Vec<Said<'a>>,
}

/// What a sentence says, with the number in it, and the sentence with its place when that is another one than the structure's.
struct Said<'a> {
    says: &'a Says,
    number: Option<u64>,
    quoted: String,
}

/// `Last-Stream-ID` is `last_stream_id`.
pub fn snake(own: &str) -> String {
    let own = own.to_lowercase().replace(['\'', '.'], "");
    own.split([' ', '-', '/']).filter(|word| !word.is_empty()).collect::<Vec<_>>().join("_")
}

/// So many bits as bytes.
fn bytes(bits: u64) -> Result<u64> {
    ensure!(bits.is_multiple_of(8), "{bits} bits are no bytes");
    Ok(bits / 8)
}

/// The field of another structure that this one is identical to. A length that nobody says here is the one that it has there.
fn as_in<'a>(field: &Drawn, of: &str, of_text: &[&'a Structure]) -> Result<&'a Drawn> {
    let other = of_text.iter().find(|own| own.name == of).with_context(|| format!("there is no {of}"))?;
    let other = other.fields.iter().find(|own| own.name == field.name);
    let other = other.with_context(|| format!("{of} has no {}", field.name))?;
    let is_open = field.extent == Extent::Between(None, None);
    let is_same = (is_open || field.extent == other.extent)
        && field.value == other.value
        && (field.is_optional, field.is_repeated) == (other.is_optional, other.is_repeated);
    ensure!(is_same, "{} is another field in {of}", field.name);
    Ok(other)
}

impl Named<'_> {
    fn is(&self, says: &Says) -> bool {
        self.said.iter().any(|own| own.says == says)
    }

    /// The field in an expression.
    fn own(&self) -> String {
        format!("{{{}}}", self.name)
    }

    /// The number that it is.
    fn value(&self) -> String {
        if self.drawn.extent == Extent::Variable { format!("{}.value", self.own()) } else { self.own() }
    }

    /// The structure or the frames that it is, by a sentence or by its own name: "By convention, individual fields reference a complex field by
    /// using the name of the complex field" (RFC 9000, 1.3). A field with the name of the structure that it is in is not that one.
    fn refers<'b>(&'b self, within: &str, others: &Others) -> Option<&'b String> {
        let said = self.said.iter().find_map(|own| match own.says {
            Says::One(name, _) | Says::Several(name, _) => Some(name),
            _ => None,
        });
        let is_other = |own: &&String| **own != ENCRYPTED && **own != within && others.contains_key(*own);
        said.or(Some(&self.drawn.name).filter(is_other))
    }

    fn quoted(&self) -> String {
        self.said.iter().map(|own| own.quoted.as_str()).collect()
    }
}

impl<'a> Packet<'a> {
    /// `of_text` are all structures of its text, and its items about fields.
    pub fn new(
        (text, section, drawn): (&'static str, &'a str, &'a Structure),
        called: &'a str,
        filled: &Filled<'a>,
        (of_text, items): (&[&'a Structure], &[Item]),
    ) -> Result<Packet<'a>> {
        for name in drawn.fields.iter().filter_map(|field| field.value.as_ref()?.name.as_ref()) {
            let is_it = |own: &Sentence| own.place.text == text && own.says == Says::Name(name.clone());
            ensure!(filled.iter().any(|(own, _)| is_it(own)), "nobody says what {name} is");
        }
        let mut fields: Vec<Named> = Vec::new();
        for field in &drawn.fields {
            let own = match &field.comment {
                Some((_, said)) if field.name == IN_PARTS => said,
                _ => &field.name,
            };
            // `Reserved` and `Unused Flags` can be there more than once.
            let same = fields.iter().filter(|other| other.drawn.name == field.name && field.name != IN_PARTS);
            let name = match same.count() {
                0 => snake(own),
                before => format!("{}_{}", snake(own), before + 1),
            };
            let other = CALLED.iter().find(|(of, field, _)| *of == text && field == own);
            let called = other.map_or(own.as_str(), |(.., other)| other).to_string();
            let is_about = |sentence: &Sentence| {
                sentence.field == called && sentence.of.iter().any(|place| place.has(text, section))
            };
            let items: Vec<&Item> =
                items.iter().filter(|own| own.is_about(section, [&field.name, &called])).collect();
            let quoted = |own: &&Item| format!("\"{}\" ({}, {})", own.words, cited(text), own.section);
            let item = items.iter().map(quoted).collect::<Vec<_>>().join(" ");
            let mut said = Vec::new();
            for (sentence, values) in filled.iter().filter(|(sentence, _)| is_about(sentence)) {
                let words =
                    values.iter().fold(sentence.words.clone(), |words, own| words.replacen("{n}", own, 1));
                let place = &sentence.place;
                let is_here = place.text == text && place.section == section;
                let place =
                    if is_here { String::new() } else { format!(" ({})", at(&place.text, &place.section)) };
                let number = values.first().map(|value| number(value)).transpose()?;
                // What the item has stands there.
                let has = |own: &&Item| own.section == sentence.place.section && own.words.contains(&words);
                let is_said = sentence.place.text == text && items.iter().any(has);
                let quoted = if is_said { String::new() } else { format!(" \"{words}\"{place}") };
                said.push(Said { says: &sentence.says, number, quoted });
            }
            let like =
                said.iter().find_map(|own| if let Says::Like(of) = own.says { Some(of) } else { None });
            let own = like.map(|of| as_in(field, of, of_text)).transpose()?.unwrap_or(field);
            let item = Some(item).filter(|own| !own.is_empty());
            fields.push(Named { drawn: with_sentences(own, &said)?, called, name, item, said });
        }
        // Of two packets in one section, one can say the length of a field that who reads the other one has to know.
        let counts = |own: &Said| if let Says::Bytes(of, _) = own.says { Some(of.clone()) } else { None };
        let counted: Vec<String> =
            fields.iter().flat_map(|field| field.said.iter().filter_map(counts)).collect();
        for field in fields.iter_mut().filter(|field| counted.contains(&field.called)) {
            field.said.retain(|own| *own.says != Says::Known);
        }
        Ok(Packet { text, section, place: at(text, section), drawn, called, name: camel(called), fields })
    }

    /// Where it is, as the library says it.
    #[cfg(test)]
    pub fn place(&self) -> &str {
        &self.place
    }

    /// Another text has it too.
    pub fn is_in(&mut self, text: &str, section: &str) {
        self.place += &format!("; {}", at(text, section));
    }

    /// The field that says how many bytes this one has, by its name: `Label Length` before `Label`.
    fn count_by_name(&self, own: &Named) -> Option<&Named<'a>> {
        let is_one = LENGTHS_BY_NAME.contains(&(self.text, self.called));
        let count = self.fields.iter().find(|field| field.called == format!("{} Length", own.called));
        count.filter(|_| is_one)
    }

    /// Whether a sentence speaks of one of its fields.
    pub fn uses(&self, sentence: &Sentence) -> bool {
        self.fields.iter().flat_map(|field| &field.said).any(|own| std::ptr::eq(own.says, &sentence.says))
    }

    /// The other structures that its fields are.
    pub fn used(&self, others: &Others) -> Vec<String> {
        self.fields.iter().filter_map(|field| field.refers(self.called, others)).cloned().collect()
    }

    /// How many bytes it has, when these are always as many.
    pub fn fixed(&self) -> Option<u64> {
        let bits = self.fields.iter().map(|own| match own.drawn.extent {
            Extent::Bits(bits) if !own.drawn.is_optional && !own.drawn.is_repeated => Some(bits),
            _ => None,
        });
        bits.sum::<Option<u64>>().map(|bits| bits / 8)
    }

    /// The first and the last value of the field that says what kind of frame it is.
    pub fn types(&self, field: &str) -> Option<(u64, u64)> {
        let value = self.fields.iter().find(|own| own.drawn.name == field)?.drawn.value.as_ref()?;
        Some((value.first, value.last.unwrap_or(value.first)))
    }

    /// Whether it counts the bytes of all that is behind some field.
    pub fn counts_all(&self) -> bool {
        self.fields.iter().flat_map(|field| &field.said).any(|own| matches!(own.says, Says::Behind(_)))
    }

    fn field(&self, called: &str) -> Result<&Named<'a>> {
        let found = self.fields.iter().find(|own| own.called == called);
        found.with_context(|| format!("it has no {called}"))
    }

    /// The first field of which something is said, and what that is.
    fn whom<T>(&self, is_it: impl Fn(&Said) -> Option<T>) -> Option<(&Named<'a>, T)> {
        self.fields.iter().find_map(|field| Some((field, field.said.iter().find_map(&is_it)?)))
    }

    /// When a field is there, by what is read before it.
    fn when(&self, own: &Named) -> Result<Option<Expression>> {
        if !own.drawn.is_optional || own.is(&Says::More) {
            return Ok(None);
        }
        for said in &own.said {
            match (said.says, said.number) {
                (Says::Flag(flag), _) => return Ok(Some(Expression(self.field(flag)?.own()))),
                (Says::Type(is), Some(number)) => {
                    let sign = if *is { "=" } else { "≠" };
                    let of = self.field("Type")?.own();
                    return Ok(Some(Expression(format!("{of} {sign} {number:#04x}"))));
                }
                _ => {}
            }
        }
        let bit = self.whom(|said| match said.says {
            Says::Bit(bit, Some(with)) if *with == own.called => Some(format!("{{{}}}", snake(bit))),
            _ => None,
        });
        let (_, bit) = bit.with_context(|| format!("nobody says when {} is there", own.called))?;
        Ok(Some(Expression(bit)))
    }

    /// How many bytes a field has, and whether all numbers of them that can be said are right.
    fn size(&self, own: &Named, known: &mut Vec<(String, String)>) -> Result<(Size, bool)> {
        let count = self.whom(|said| match said.says {
            Says::Bytes(of, less) if *of == own.called => Some(*less),
            _ => None,
        });
        let count = count.or_else(|| Some((self.count_by_name(own)?, 0)));
        let Some((count, less)) = count else {
            for said in &own.said {
                if let (Says::With(other), Some(all)) = (said.says, said.number) {
                    let other = self.field(other)?;
                    // It has what the other one leaves.
                    let is_rest = matches!(
                        (own.drawn.extent, other.drawn.extent),
                        (Extent::Between(Some(least), Some(most)), Extent::Between(Some(from), Some(to)))
                            if least + to == 8 * all && most + from == 8 * all
                    );
                    ensure!(is_rest, "{} and {} are not {all} bytes together", own.called, other.called);
                    return Ok((Size::Is(Expression(format!("{all} - {}.size", other.own()))), true));
                }
            }
            if own.is(&Says::Known) {
                let param = format!("{}_length", own.name);
                known.push((param.clone(), "Nat".into()));
                return Ok((Size::Is(Expression(param)), false));
            }
            return Ok((Size::Rest, false));
        };
        let mut is_all = false;
        if let (Extent::Between(least, most), Extent::Bits(bits)) = (own.drawn.extent, count.drawn.extent) {
            // What the length can say, and what the field can have.
            let said = (less, (1 << bits) - 1 + less);
            let least = least.map(bytes).transpose()?.unwrap_or(0);
            let most = most.map(bytes).transpose()?.unwrap_or(said.1);
            ensure!(
                said.0 <= least && most <= said.1,
                "{} can have a length that nobody can say",
                own.called
            );
            is_all = said == (least, most);
        }
        let size = match (count.drawn.is_optional, own.is(&Says::ToTheEnd)) {
            (false, false) if less > 0 => Size::Is(Expression(format!("{} + {less}", count.value()))),
            (false, false) => Size::Is(Expression(count.value())),
            (true, true) => Size::UpTo(Expression(format!("{}.map (·.value)", count.own()))),
            (true, false) => Size::Is(Expression(format!("{}.getD 0", count.own()))),
            (false, true) => bail!("{} goes to the end, and has a length", own.called),
        };
        Ok((size, is_all))
    }

    /// What a field is. When it begins inside of a byte, how many bits it has at least says nothing of its bytes.
    fn kind(
        &self,
        own: &Named,
        others: &Others,
        known: &mut Vec<(String, String)>,
        is_inside: bool,
    ) -> Result<Kind> {
        let drawn = &own.drawn;
        let other = own.refers(self.called, others);
        let other =
            other.map(|name| others.get(name).with_context(|| format!("there is no {name}"))).transpose()?;
        let one = match (drawn.extent, other) {
            (extent, Some(Other { path, bytes, shape })) => {
                let is_it = match extent {
                    Extent::Bits(bits) => *bytes == Some(self::bytes(bits)?),
                    // A frame has a byte at least, its type.
                    Extent::Between(least, most) => {
                        most.is_none() && least.is_none_or(|least| least == 8 && drawn.name == ANY_FRAME)
                    }
                    Extent::Variable => false,
                };
                ensure!(is_it, "{} has another length than {path}", drawn.name);
                Kind::Structure(path.clone(), *bytes, *shape)
            }
            (Extent::Bits(bits), _) if own.is(&Says::AreBytes) => {
                Kind::Bytes(Size::Is(Expression(bytes(bits)?.to_string())), 0, None)
            }
            (Extent::Bits(bits), _) => Kind::Bits(bits),
            (Extent::Variable, _) if own.is(&Says::Shortest) => Kind::Least,
            (Extent::Variable, _) => Kind::Variable,
            (Extent::Between(least, most), _) => match self.size(own, known)? {
                (size, true) => Kind::Bytes(size, 0, None),
                (size, false) if is_inside => Kind::Bytes(size, 0, None),
                (size, false) => {
                    let least = least.map(bytes).transpose()?.unwrap_or(0);
                    Kind::Bytes(size, least, most.map(bytes).transpose()?)
                }
            },
        };
        let padded = own.said.iter().find_map(|said| match said.says {
            Says::One(_, padding) | Says::Several(_, padding) if *padding != Padding::No => {
                Some((said.number, *padding == Padding::ButTheLast))
            }
            _ => None,
        });
        let one = match padded {
            Some((to, can_miss)) => Kind::Padded(
                Box::new(one),
                to.context("nobody says to how many bytes it is padded")?,
                can_miss,
            ),
            None => one,
        };
        if own.is(&Says::More) {
            return Ok(Kind::Maybe(Box::new(one)));
        }
        if !drawn.is_repeated {
            return Ok(one);
        }
        let count = self.whom(|said| (*said.says == Says::Times(own.called.clone())).then_some(()));
        let count = count.map_or(Size::Rest, |(count, ())| Size::Is(Expression(count.value())));
        Ok(Kind::Many(Box::new(one), count))
    }

    /// What a field says, and between which values it is.
    fn role(&self, own: &Named, kind: &Kind) -> Result<(Role, Option<(u64, u64)>)> {
        let is = |value: String| Role::Own(Some(Expression(value)));
        let shown = |value: u64| match kind {
            Kind::Bits(1) => (value == 1).to_string(),
            _ => format!("{value:#04x}"),
        };
        let Some(value) = &own.drawn.value else {
            let flag = Says::Flag(own.called.clone());
            return Ok(match self.whom(|said| (*said.says == flag).then_some(())) {
                Some((with, ())) => (Role::Determined(Expression(format!("{}.isSome", with.own()))), None),
                None if own.is(&Says::Zero) => (is(shown(0)), None),
                None if own.is(&Says::Mask) => (is("false".into()), None),
                None if own.drawn.is_optional => (is("none".into()), None),
                None if own.called == PADDING => (is(".empty".into()), None),
                None => (Role::Own(None), None),
            });
        };
        let Some(last) = value.last else {
            return Ok(match kind {
                _ if own.is(&Says::Free) || own.is(&Says::Zero) => (is(shown(value.first)), None),
                // How many bytes a number of variable length takes still says something.
                Kind::Variable => (is(shown(value.first)), Some((value.first, value.first))),
                _ => (Role::Constant(value.first), None),
            });
        };
        let with = self.whom(|said| match said.says {
            Says::Type(is) => Some((*is, said.number?)),
            _ => None,
        });
        let Some((with, (is, number))) = with else {
            return Ok((Role::Own(None), Some((value.first, last))));
        };
        // One of two types has the field, and the other one has not.
        ensure!(value.has(number) && last == value.first + 1, "{} has other types", self.drawn.name);
        let other = value.first + last - number;
        let (with_it, without) = if is { (number, other) } else { (other, number) };
        let own = format!("bif {}.isSome then {with_it:#04x} else {without:#04x}", with.own());
        Ok((Role::Determined(Expression(own)), None))
    }

    /// The bits of a type that say something, behind those that are the same in all of its values.
    fn bits(&self, own: &Named, is_shown: bool) -> Result<Option<Node>> {
        let bits: Vec<&Said> = own.said.iter().filter(|said| matches!(said.says, Says::Bit(..))).collect();
        if bits.is_empty() {
            return Ok(None);
        }
        let all: u64 = 1 << bits.len();
        let value = own.drawn.value.as_ref().context("a type without a value")?;
        let is_it = value.first % all == 0 && value.last == Some(value.first + all - 1) && value.first < 64;
        ensure!(is_it, "{} has other types than its bits say", self.drawn.name);
        let mut found = vec![Field {
            said: own.drawn.name.clone(),
            name: own.name.clone(),
            kind: Kind::Bits(8 - bits.len() as u64),
            role: Role::Constant(value.first / all),
            when: None,
            range: None,
            doc: String::new(),
        }];
        for (place, said) in bits.iter().rev().enumerate().rev() {
            ensure!(said.number == Some(1 << place), "the bits of {} stand elsewhere", self.drawn.name);
            let Says::Bit(bit, with) = said.says else { continue };
            let role = match with {
                Some(with) => Role::Determined(Expression(format!("{}.isSome", self.field(with)?.own()))),
                None => Role::Own(Some(Expression("false".into()))),
            };
            let of = if is_shown { format!("A bit of `{}`.", own.drawn.said()) } else { String::new() };
            found.push(Field {
                said: format!("{bit} bit"),
                name: snake(bit),
                kind: Kind::Bits(1),
                role,
                when: None,
                range: None,
                doc: of + &said.quoted,
            });
        }
        Ok(Some(Node::Group(found, On::Least)))
    }

    /// The fields as they are written, and for each the place among them of what has it.
    fn nodes(
        &self,
        others: &Others,
        known: &mut Vec<(String, String)>,
        is_shown: bool,
    ) -> Result<(Vec<Node>, Vec<usize>)> {
        let shown = |doc: String| if is_shown { doc } else { String::new() };
        let (mut nodes, mut places) = (Vec::new(), Vec::new());
        // Fields that do not fill up a byte yet, and how many bits they have.
        let (mut open, mut bits): (Vec<Field>, u64) = (Vec::new(), 0);
        for own in &self.fields {
            places.push(nodes.len());
            if let Some(node) = self.bits(own, is_shown)? {
                nodes.push(node);
                continue;
            }
            let kind = self.kind(own, others, known, bits > 0)?;
            let (role, range) = self.role(own, &kind)?;
            let comment = own.drawn.comment.as_ref().filter(|(_, said)| *said != own.called);
            // Below a ruler of bits it stands behind the name in brackets.
            let comment = comment.map_or(String::new(), |(_, said)| match self.drawn.picture {
                Some(_) => format!(" ({said})"),
                None => format!(" {said}."),
            });
            let doc = own.quoted() + &comment;
            // What is drawn below bits stands above all fields.
            let is_shown = is_shown && self.drawn.picture.is_none();
            let doc = match (&own.item, is_shown, doc.is_empty()) {
                (Some(item), ..) => format!("{item}{doc}"),
                (None, true, true) => format!("`{}`", own.drawn.said()),
                (None, true, false) => format!("`{}`:{doc}", own.drawn.said()),
                _ => doc,
            };
            let (said, name, when) = (own.drawn.name.clone(), own.name.clone(), self.when(own)?);
            let mut field = Field { said, name, kind, role, when, range, doc };
            match field.kind {
                Kind::Bits(own) if bits > 0 || own % 8 > 0 => {
                    open.push(field);
                    bits += own;
                }
                // "values in this format always end on a byte boundary" (RFC 9000, 1.3)
                Kind::Bytes(Size::Rest, ..) if bits > 0 => {
                    let Extent::Between(Some(least), None) = own.drawn.extent else {
                        bail!("nobody says its least")
                    };
                    let first = 8 - bits % 8;
                    ensure!((least - first) % 8 == 0, "{} ends inside of a byte", field.said);
                    let rest = Field {
                        name: format!("{}_rest", field.name),
                        kind: Kind::Bytes(Size::Rest, (least - first) / 8, None),
                        doc: shown(format!("What is behind them of `{}`.", own.drawn.said())),
                        ..field.clone()
                    };
                    field.kind = Kind::Bits(first);
                    field.doc =
                        shown(format!("The first bits of `{}`, up to the end of a byte.", own.drawn.said()));
                    open.push(field);
                    nodes.push(Node::Group(std::mem::take(&mut open), On::Bytes((bits + first) / 8)));
                    nodes.push(Node::Alone(rest));
                    bits = 0;
                }
                _ => {
                    ensure!(bits == 0, "{} begins inside of a byte", field.said);
                    nodes.push(Node::Alone(field));
                }
            }
            if bits > 0 && bits % 8 == 0 {
                nodes.push(Node::Group(std::mem::take(&mut open), On::Bytes(bits / 8)));
                bits = 0;
            }
        }
        ensure!(open.is_empty(), "it ends inside of a byte");
        Ok((nodes, places))
    }

    /// That the flags stand in their bytes where the sentences say.
    fn check_flags(&self) -> Result<()> {
        let mut at = 0;
        for own in &self.fields {
            let Extent::Bits(bits) = own.drawn.extent else { break };
            at += bits;
            for said in own.said.iter().filter(|said| *said.says == Says::Mask) {
                let is_there = bits == 1 && said.number == Some(1 << ((8 - at % 8) % 8));
                ensure!(is_there, "{} is not where a sentence says:{}", own.called, said.quoted);
            }
        }
        Ok(())
    }

    /// What Lean has of it. When `is_shown` is false, the comments do not show how the text draws it.
    pub fn layout(&self, others: &Others, is_shown: bool) -> Result<Layout> {
        self.check_flags()?;
        let mut known = Vec::new();
        let (mut nodes, places) = self.nodes(others, &mut known, is_shown)?;
        for by in &self.fields {
            for said in &by.said {
                let value = match said.says {
                    Says::Bytes(of, 0) => format!("{}.size", self.field(of)?.own()),
                    Says::Bytes(of, less) => format!("{}.size - {less}", self.field(of)?.own()),
                    Says::Times(of) => format!("{}.length", self.field(of)?.own()),
                    Says::All => {
                        let at = places[self.fields.iter().position(|own| own.name == by.name).unwrap_or(0)];
                        if let Some(value) = &by.drawn.value {
                            let Expression(size) = layout::size(&nodes)?;
                            ensure!(
                                size == value.first.to_string(),
                                "it has {size} bytes, and says {}",
                                value.first
                            );
                            continue;
                        }
                        let rest = nodes.split_off(at + 1);
                        let Some(Node::Alone(count)) = nodes.pop() else {
                            bail!("{} is a part of a byte", by.called)
                        };
                        let before = layout::size(&nodes)?.0.parse().ok();
                        let before =
                            before.with_context(|| format!("what is before {} has no length", by.called))?;
                        nodes.push(Node::Counting(count, before, rest));
                        continue;
                    }
                    Says::Behind(of) => {
                        let first =
                            self.fields.iter().position(|own| own.called == *of).context("no such field")?;
                        let rest = nodes.split_off(places[first] + 1);
                        let Expression(size) = layout::size(&rest)?;
                        if let Some(value) = &by.drawn.value {
                            // It is always the same.
                            ensure!(
                                size == value.first.to_string(),
                                "it has {size} bytes, and says {}",
                                value.first
                            );
                            nodes.extend(rest);
                            continue;
                        }
                        nodes.push(sized(Expression(by.value()), rest));
                        size
                    }
                    _ => continue,
                };
                set(&mut nodes, &by.name, &value);
            }
        }
        for own in &self.fields {
            if let Some(count) = self.count_by_name(own) {
                set(&mut nodes, &count.name, &format!("{}.size", own.own()));
            }
        }
        // What is said of the fields that Lean does not have.
        let mut more = String::new();
        for own in &self.fields {
            let mut fields = nodes.iter().flat_map(Node::fields);
            if fields.any(|field| field.name == own.name && field.is_own()) {
                continue;
            }
            // A bit that says something of its own is there.
            let said = own.said.iter().filter(|said| !matches!(said.says, Says::Bit(_, None)));
            let said: String = said.map(|said| said.quoted.as_str()).collect();
            let comment = own.drawn.comment.as_ref().filter(|_| self.drawn.picture.is_none());
            let comment = comment.map_or(String::new(), |(_, said)| format!(" {said}."));
            if let Some(item) = &own.item {
                let _ = write!(more, " {item}{said}{comment}");
            } else if !said.is_empty() || !comment.is_empty() {
                let _ = write!(more, " {}:{said}{comment}", own.drawn.name);
            }
        }
        let doc = format!("{} ({})", self.drawn.name, self.place);
        let mut drawing = if is_shown { self.drawn.print() } else { Vec::new() };
        let count = if self.drawn.picture.is_none() { drawing.len() } else { 0 };
        for line in drawing.iter_mut().take(count.saturating_sub(1)).skip(1).filter(|line| !line.is_empty()) {
            line.insert_str(0, "  ");
        }
        Ok(Layout { name: self.name.clone(), doc, drawing, more, nodes, known })
    }
}

/// A field with what sentences say of it otherwise than a drawing.
fn with_sentences<'a>(own: &'a Drawn, said: &[Said]) -> Result<Cow<'a, Drawn>> {
    let mut own = Cow::Borrowed(own);
    for said in said {
        let number = || said.number.with_context(|| format!("no number is in{}", said.quoted));
        match said.says {
            Says::Is => {
                ensure!(own.value.is_none(), "{} has a value already", own.name);
                own.to_mut().value = Some(Value::is(number()?, String::new()));
            }
            Says::Bits => own.to_mut().extent = Extent::Bits(number()?),
            Says::One(..) => own.to_mut().extent = Extent::Between(None, None),
            Says::Several(..) => {
                let own = own.to_mut();
                (own.extent, own.is_repeated) = (Extent::Between(None, None), true);
            }
            _ => {}
        }
    }
    Ok(own)
}

/// Says that a field has this value. How many bytes it takes, and whether it is there, it still says itself.
fn set(nodes: &mut [Node], name: &str, value: &str) {
    for field in nodes.iter_mut().flat_map(Node::fields_mut).filter(|field| field.name == name) {
        let is = |value: String| Role::Own(Some(Expression(value)));
        field.role = match (&field.kind, &field.when) {
            (Kind::Variable, None) => is(format!(".of {}", bracketed(value))),
            (Kind::Variable, Some(_)) => is(format!("some (.of {})", bracketed(value))),
            (_, Some(_)) => is(format!("if {value} = 0 then none else some {}", bracketed(value))),
            (_, None) => Role::Determined(Expression(value.into())),
        };
    }
}

/// What has so many bytes: of one field, these are its own.
fn sized(size: Expression, mut nodes: Vec<Node>) -> Node {
    if let [Node::Alone(Field { kind: Kind::Bytes(own @ Size::Rest, ..), .. })] = &mut nodes[..] {
        *own = Size::Is(size);
        return nodes.remove(0);
    }
    Node::Sized(size, nodes)
}
