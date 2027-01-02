//! Fonts that nobody made, with rules for their glyphs (spec 064 FR6): every type of lookup of `GSUB` and `GPOS` in each of its formats, with random flags, classes of glyphs, sets of marks and features.
//! A font is the same for a seed. What it has is kept as rules, and not as bytes, so that a font in which two engines differ can lose one rule after the other until nothing more can go (`smaller`).

use std::fmt;

use crate::engines::{Random, sfnt, u16s, u32s};
use crate::made::words;

type Glyph = u16;
type Anchor = (i64, i64);
/// The placement across and up, and the advances.
type Value = [i64; 4];

/// A sequence of a context: each place has the glyphs that can stand there.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Sequence {
    /// The nearest one first.
    before: Vec<Vec<Glyph>>,
    input: Vec<Vec<Glyph>>,
    after: Vec<Vec<Glyph>>,
    /// At which place of the sequence which lookup is applied.
    does: Vec<(u16, u16)>,
}

/// What a subtable says.
#[derive(Clone, Debug, PartialEq)]
pub enum Rules {
    Single(Vec<(Glyph, Glyph)>),
    Multiple(Vec<(Glyph, Vec<Glyph>)>),
    Alternate(Vec<(Glyph, Vec<Glyph>)>),
    /// The components and the ligature, those that come first preferred.
    Ligature(Vec<(Vec<Glyph>, Glyph)>),
    /// Sequences that are tried one after the other, with or without what is around them, in one of three formats.
    Context {
        format: i64,
        is_chained: bool,
        sequences: Vec<Sequence>,
    },
    Reverse {
        before: Vec<Vec<Glyph>>,
        glyphs: Vec<(Glyph, Glyph)>,
        after: Vec<Vec<Glyph>>,
    },
    Adjust(Vec<(Glyph, Value)>),
    Pair(Vec<(Glyph, Glyph, Value, Value)>),
    /// Classes of the first and of the second glyph from 1 on, and a value for each two of them, class 0 included.
    PairOfClasses {
        covers: Vec<Glyph>,
        first: Vec<Vec<Glyph>>,
        second: Vec<Vec<Glyph>>,
        values: Vec<Vec<(Value, Value)>>,
    },
    Cursive(Vec<(Glyph, Option<Anchor>, Option<Anchor>)>),
    /// Marks with their class and anchor, and what they go on, with an anchor for each class.
    OnBase {
        is_mark: bool,
        marks: Vec<(Glyph, usize, Anchor)>,
        bases: Vec<(Glyph, Vec<Option<Anchor>>)>,
    },
    OnLigature {
        marks: Vec<(Glyph, usize, Anchor)>,
        ligatures: Vec<(Glyph, Vec<Vec<Option<Anchor>>>)>,
    },
}

#[derive(Clone, Debug, PartialEq)]
pub struct Lookup {
    /// The features that it is for; without one only contexts come to it.
    features: Vec<&'static str>,
    flag: i64,
    set: Option<usize>,
    is_extension: bool,
    subtables: Vec<Rules>,
}

/// A font by what it says.
#[derive(Clone, Debug, PartialEq)]
pub struct Layout {
    /// The characters, whose glyphs are 1 and so on, and how many glyphs there are more.
    pub characters: Vec<u32>,
    more: usize,
    tag: &'static str,
    /// By glyph: its class, and that of a mark.
    classes: Vec<i64>,
    mark_classes: Vec<i64>,
    has_classes: bool,
    sets: Vec<Vec<Glyph>>,
    substitutions: Vec<Lookup>,
    positions: Vec<Lookup>,
    widths: Vec<i64>,
}

/// A script with some of its characters, and the features that its text has.
pub struct Script {
    pub name: &'static str,
    pub direction: &'static str,
    tag: &'static str,
    pub letters: &'static [u32],
    pub marks: &'static [u32],
    substitutions: &'static [&'static str],
    positions: &'static [&'static str],
}

pub const SCRIPTS: &[Script] = &[Script {
    name: "Latn",
    direction: "ltr",
    tag: "latn",
    letters: &[0x61, 0x62, 0x63, 0x64, 0x65, 0x66],
    marks: &[0x0301, 0x0302, 0x0323],
    substitutions: &["ccmp", "liga", "calt", "clig", "rlig", "locl", "rclt"],
    positions: &["kern", "mark", "mkmk", "curs", "dist", "abvm"],
}];

/// Characters that nobody sees, and one that signs without a letter stand on.
const OTHERS: [u32; 5] = [0x200D, 0x200C, 0x034F, 0x0020, 0x25CC];

/// Parts one behind the other from a place on, each with its offset.
fn placed(start: usize, parts: &[Vec<u8>]) -> (Vec<i64>, Vec<u8>) {
    let (mut offsets, mut data) = (Vec::new(), Vec::new());
    for part in parts {
        offsets.push(if part.is_empty() { 0 } else { (start + data.len()) as i64 });
        data.extend(part);
    }
    (offsets, data)
}

/// A table of numbers in which some are offsets to parts behind it.
#[derive(Default)]
struct Table {
    numbers: Vec<i64>,
    parts: Vec<(usize, Vec<u8>)>,
}

impl Table {
    fn of(numbers: &[i64]) -> Table {
        Table { numbers: numbers.to_vec(), parts: Vec::new() }
    }

    fn part(&mut self, part: Vec<u8>) {
        if !part.is_empty() {
            self.parts.push((self.numbers.len(), part));
        }
        self.numbers.push(0);
    }

    fn bytes(mut self) -> Vec<u8> {
        let start = 2 * self.numbers.len();
        let parts: Vec<Vec<u8>> = self.parts.iter().map(|(_, part)| part.clone()).collect();
        let (offsets, data) = placed(start, &parts);
        for ((at, _), offset) in self.parts.iter().zip(offsets) {
            self.numbers[*at] = offset;
        }
        [words(&self.numbers), data].concat()
    }
}

/// A coverage table, as a list or, where that is as good, in ranges.
fn coverage(glyphs: &[Glyph]) -> Vec<u8> {
    let mut all = glyphs.to_vec();
    all.sort_unstable();
    all.dedup();
    let is_range = all.len() > 2 && all.windows(2).all(|two| two[1] == two[0] + 1);
    let numbers: Vec<i64> = all.iter().map(|&glyph| i64::from(glyph)).collect();
    if is_range {
        return words(&[2, 1, numbers[0], numbers[numbers.len() - 1], 0]);
    }
    words(&[&[1, numbers.len() as i64], &numbers[..]].concat())
}

/// Classes of glyphs: the first list has class 1.
fn classes(all: &[Vec<Glyph>]) -> Vec<u8> {
    let mut own: Vec<(Glyph, i64)> = all
        .iter()
        .enumerate()
        .flat_map(|(k, glyphs)| glyphs.iter().map(move |&g| (g, k as i64 + 1)))
        .collect();
    own.sort_unstable();
    own.dedup_by_key(|(glyph, _)| *glyph);
    let ranges: Vec<i64> =
        own.iter().flat_map(|&(glyph, class)| [glyph.into(), glyph.into(), class]).collect();
    words(&[&[2, own.len() as i64], &ranges[..]].concat())
}

fn anchor(of: Option<Anchor>) -> Vec<u8> {
    of.map_or_else(Vec::new, |(x, y)| words(&[1, x, y]))
}

/// Rows by their first glyph, in the order of their coverage table: two rows with one glyph are one.
fn by_glyph<T: Clone>(rows: &[(Glyph, T)]) -> Vec<(Glyph, T)> {
    let mut all: Vec<(Glyph, T)> = Vec::new();
    for (glyph, own) in rows {
        if !all.iter().any(|(there, _)| there == glyph) {
            all.push((*glyph, own.clone()));
        }
    }
    all.sort_by_key(|(glyph, _)| *glyph);
    all
}

fn first_of<T>(rows: &[(Glyph, T)]) -> Vec<Glyph> {
    rows.iter().map(|(glyph, _)| *glyph).collect()
}

fn does(all: &[(u16, u16)]) -> Vec<i64> {
    all.iter().flat_map(|&(place, lookup)| [i64::from(place), i64::from(lookup)]).collect()
}

/// A list that has its own length before it.
fn counted(all: &[i64]) -> Vec<i64> {
    [&[all.len() as i64], all].concat()
}

/// A sequence of glyphs or classes, one at each place, as its table. The first glyph is not in it.
fn rule(is_chained: bool, [before, input, after]: [Vec<i64>; 3], of: &Sequence) -> Vec<u8> {
    let input = [&[input.len() as i64], &input[1..]].concat();
    let own = does(&of.does);
    if is_chained {
        return words(&[counted(&before), input, counted(&after), vec![of.does.len() as i64], own].concat());
    }
    words(&[vec![input[0], of.does.len() as i64], input[1..].to_vec(), own].concat())
}

/// Sets of rules by their first glyph or class, from 0 or from the first glyph on.
fn sets(head: Table, rules: &[Vec<Vec<u8>>]) -> Vec<u8> {
    let mut table = head;
    table.numbers.push(rules.len() as i64);
    for own in rules {
        let mut set = Table::of(&[own.len() as i64]);
        own.iter().for_each(|rule| set.part(rule.clone()));
        table.part(if own.is_empty() { Vec::new() } else { set.bytes() });
    }
    table.bytes()
}

impl Rules {
    /// The type of a lookup that has such rules, in `GSUB` or in `GPOS`.
    fn kind(&self, is_position: bool) -> i64 {
        match self {
            Rules::Single(_) | Rules::Adjust(_) => 1,
            Rules::Multiple(_) | Rules::Pair(_) | Rules::PairOfClasses { .. } => 2,
            Rules::Alternate(_) | Rules::Cursive(_) => 3,
            Rules::Ligature(_) => 4,
            Rules::OnBase { is_mark, .. } => 4 + 2 * i64::from(*is_mark),
            Rules::OnLigature { .. } => 5,
            Rules::Context { is_chained, .. } => 5 + i64::from(*is_chained) + 2 * i64::from(is_position),
            Rules::Reverse { .. } => 8,
        }
    }

    fn bytes(&self) -> Vec<u8> {
        match self {
            Rules::Single(all) => {
                let all = by_glyph(all);
                let glyphs = first_of(&all);
                let deltas: Vec<i64> = all.iter().map(|&(a, b)| i64::from(b) - i64::from(a)).collect();
                let mut table =
                    Table::of(&[if deltas.windows(2).all(|two| two[0] == two[1]) { 1 } else { 2 }]);
                table.part(coverage(&glyphs));
                if table.numbers[0] == 1 {
                    table.numbers.push(deltas.first().copied().unwrap_or(0));
                } else {
                    let new: Vec<i64> = all.iter().map(|(_, glyph)| i64::from(*glyph)).collect();
                    table.numbers.extend(counted(&new));
                }
                table.bytes()
            }
            Rules::Multiple(all) | Rules::Alternate(all) => {
                let all = by_glyph(all);
                let mut table = Table::of(&[1]);
                table.part(coverage(&first_of(&all)));
                table.numbers.push(all.len() as i64);
                for (_, glyphs) in &all {
                    let glyphs: Vec<i64> = glyphs.iter().map(|&g| i64::from(g)).collect();
                    table.part(words(&counted(&glyphs)));
                }
                table.bytes()
            }
            Rules::Ligature(all) => {
                let mut firsts: Vec<Glyph> = all.iter().map(|(from, _)| from[0]).collect();
                firsts.sort_unstable();
                firsts.dedup();
                let mut head = Table::of(&[1]);
                head.part(coverage(&firsts));
                let of = |first: &Glyph| {
                    let own = all.iter().filter(|(from, _)| from[0] == *first);
                    own.map(|(from, to)| {
                        let rest = from[1..].iter().map(|&g| i64::from(g));
                        let numbers: Vec<i64> =
                            [i64::from(*to), from.len() as i64].into_iter().chain(rest).collect();
                        words(&numbers)
                    })
                    .collect()
                };
                sets(head, &firsts.iter().map(of).collect::<Vec<_>>())
            }
            Rules::Context { format, is_chained, sequences } => context(*format, *is_chained, sequences),
            Rules::Reverse { before, glyphs, after } => {
                let all = by_glyph(glyphs);
                let mut table = Table::of(&[1]);
                table.part(coverage(&first_of(&all)));
                for list in [before, after] {
                    table.numbers.push(list.len() as i64);
                    list.iter().for_each(|glyphs| table.part(coverage(glyphs)));
                }
                let new: Vec<i64> = all.iter().map(|(_, glyph)| i64::from(*glyph)).collect();
                table.numbers.extend(counted(&new));
                table.bytes()
            }
            Rules::Adjust(all) => {
                let all = by_glyph(all);
                let is_one = all.windows(2).all(|two| two[0].1 == two[1].1);
                let mut table = Table::of(&[if is_one { 1 } else { 2 }]);
                table.part(coverage(&first_of(&all)));
                table.numbers.push(0xF);
                if is_one {
                    table.numbers.extend(all.first().map_or([0; 4], |(_, value)| *value));
                } else {
                    table.numbers.push(all.len() as i64);
                    all.iter().for_each(|(_, value)| table.numbers.extend(value));
                }
                table.bytes()
            }
            Rules::Pair(all) => {
                let mut firsts: Vec<Glyph> = all.iter().map(|pair| pair.0).collect();
                firsts.sort_unstable();
                firsts.dedup();
                let has_second = all.iter().any(|pair| pair.3 != [0; 4]);
                let mut table = Table::of(&[1]);
                table.part(coverage(&firsts));
                table.numbers.extend([0xF, if has_second { 0xF } else { 0 }, firsts.len() as i64]);
                for first in &firsts {
                    let own =
                        all.iter().filter(|pair| pair.0 == *first).map(|pair| (pair.1, (pair.2, pair.3)));
                    let own = by_glyph(&own.collect::<Vec<_>>());
                    let mut set = vec![own.len() as i64];
                    for (second, (one, two)) in own {
                        set.push(second.into());
                        set.extend(one);
                        set.extend(if has_second { &two[..] } else { &[] });
                    }
                    table.part(words(&set));
                }
                table.bytes()
            }
            Rules::PairOfClasses { covers, first, second, values } => {
                let has_second = values.iter().flatten().any(|(_, two)| *two != [0; 4]);
                let mut table = Table::of(&[2]);
                table.part(coverage(covers));
                table.numbers.extend([0xF, if has_second { 0xF } else { 0 }]);
                table.part(classes(first));
                table.part(classes(second));
                table.numbers.extend([first.len() as i64 + 1, second.len() as i64 + 1]);
                for (one, two) in values.iter().flatten() {
                    table.numbers.extend(one);
                    table.numbers.extend(if has_second { &two[..] } else { &[] });
                }
                table.bytes()
            }
            Rules::Cursive(all) => {
                type Joints = (Option<Anchor>, Option<Anchor>);
                let rows: Vec<(Glyph, Joints)> =
                    all.iter().map(|(glyph, entry, exit)| (*glyph, (*entry, *exit))).collect();
                let all = by_glyph(&rows);
                let mut table = Table::of(&[1]);
                table.part(coverage(&first_of(&all)));
                table.numbers.push(all.len() as i64);
                for (_, (entry, exit)) in &all {
                    table.part(anchor(*entry));
                    table.part(anchor(*exit));
                }
                table.bytes()
            }
            Rules::OnBase { marks, bases, .. } => {
                let bases = by_glyph(bases);
                let count = bases.first().map_or(1, |(_, own)| own.len());
                let mut array = Table::of(&[bases.len() as i64]);
                bases.iter().flat_map(|(_, own)| own).for_each(|own| array.part(anchor(*own)));
                on(marks, &first_of(&bases), count, array.bytes())
            }
            Rules::OnLigature { marks, ligatures } => {
                let all = by_glyph(ligatures);
                let count = all.first().and_then(|(_, parts)| parts.first()).map_or(1, Vec::len);
                let mut array = Table::of(&[all.len() as i64]);
                for (_, parts) in &all {
                    let mut own = Table::of(&[parts.len() as i64]);
                    parts.iter().flatten().for_each(|at| own.part(anchor(*at)));
                    array.part(own.bytes());
                }
                on(marks, &first_of(&all), count, array.bytes())
            }
        }
    }
}

/// Marks on something else, which the three types have in one form.
fn on(marks: &[(Glyph, usize, Anchor)], others: &[Glyph], count: usize, array: Vec<u8>) -> Vec<u8> {
    let rows: Vec<(Glyph, (usize, Anchor))> =
        marks.iter().map(|(g, class, at)| (*g, (*class, *at))).collect();
    let marks = by_glyph(&rows);
    let mut table = Table::of(&[1]);
    table.part(coverage(&first_of(&marks)));
    table.part(coverage(others));
    table.numbers.push(count as i64);
    let mut own = Table::of(&[marks.len() as i64]);
    for (_, (class, at)) in &marks {
        own.numbers.push(*class as i64);
        own.part(anchor(Some(*at)));
    }
    table.part(own.bytes());
    table.part(array);
    table.bytes()
}

/// Sequences in one of the three formats. The first has one glyph at each place, the second one class of glyphs, and the third one sequence alone.
fn context(format: i64, is_chained: bool, sequences: &[Sequence]) -> Vec<u8> {
    let one = |places: &[Vec<Glyph>]| places.iter().map(|glyphs| i64::from(glyphs[0])).collect::<Vec<_>>();
    if format == 1 {
        let mut firsts: Vec<Glyph> = sequences.iter().map(|own| own.input[0][0]).collect();
        firsts.sort_unstable();
        firsts.dedup();
        let mut head = Table::of(&[1]);
        head.part(coverage(&firsts));
        let of = |first: &Glyph| {
            let own = sequences.iter().filter(|own| own.input[0][0] == *first);
            own.map(|own| rule(is_chained, [one(&own.before), one(&own.input), one(&own.after)], own))
                .collect()
        };
        return sets(head, &firsts.iter().map(of).collect::<Vec<_>>());
    }
    if format == 2 {
        // each list of glyphs is a class, and the same for all three places
        let mut all: Vec<Vec<Glyph>> = Vec::new();
        for glyphs in sequences.iter().flat_map(|own| own.input.iter().chain(&own.before).chain(&own.after)) {
            if !all.contains(glyphs) {
                all.push(glyphs.clone());
            }
        }
        let class = |glyphs: &Vec<Glyph>| all.iter().position(|own| own == glyphs).unwrap_or(0) as i64 + 1;
        let of = |places: &[Vec<Glyph>]| places.iter().map(class).collect::<Vec<_>>();
        let firsts: Vec<Glyph> = sequences.iter().flat_map(|own| own.input[0].clone()).collect();
        let mut head = Table::of(&[2]);
        head.part(coverage(&firsts));
        (0..if is_chained { 3 } else { 1 }).for_each(|_| head.part(classes(&all)));
        let rules = (0..=all.len() as i64).map(|k| {
            let own = sequences.iter().filter(|own| class(&own.input[0]) == k);
            own.map(|own| rule(is_chained, [of(&own.before), of(&own.input), of(&own.after)], own)).collect()
        });
        return sets(head, &rules.collect::<Vec<_>>());
    }
    let own = sequences.first().cloned().unwrap_or_default();
    let mut table = Table::of(&[3]);
    if is_chained {
        for list in [&own.before, &own.input, &own.after] {
            table.numbers.push(list.len() as i64);
            list.iter().for_each(|glyphs| table.part(coverage(glyphs)));
        }
        table.numbers.push(own.does.len() as i64);
    } else {
        table.numbers.extend([own.input.len() as i64, own.does.len() as i64]);
        own.input.iter().for_each(|glyphs| table.part(coverage(glyphs)));
    }
    table.numbers.extend(does(&own.does));
    table.bytes()
}

impl Lookup {
    fn bytes(&self, is_position: bool) -> Vec<u8> {
        let kind = self.subtables.first().map_or(1, |own| own.kind(is_position));
        let extension = if is_position { 9 } else { 7 };
        let flag = self.flag | if self.set.is_some() { 0x10 } else { 0 };
        let subtables: Vec<Vec<u8>> = self
            .subtables
            .iter()
            .map(|own| {
                let bytes = own.bytes();
                if !self.is_extension {
                    return bytes;
                }
                let mut out = words(&[1, kind]);
                u32s(&mut out, &[8]);
                [out, bytes].concat()
            })
            .collect();
        let mut head = vec![if self.is_extension { extension } else { kind }, flag, subtables.len() as i64];
        let start = 2 * (head.len() + subtables.len() + usize::from(self.set.is_some()));
        let (offsets, data) = placed(start, &subtables);
        head.extend(offsets);
        head.extend(self.set.map(|set| set as i64));
        [words(&head), data].concat()
    }
}

/// `GSUB` or `GPOS` with these lookups, for one script.
fn table(tag: &str, lookups: &[Lookup], is_position: bool) -> Vec<u8> {
    let mut tags: Vec<&str> = lookups.iter().flat_map(|own| own.features.clone()).collect();
    tags.sort_unstable();
    tags.dedup();
    let named = |tag: &str, offset: i64| {
        let mut out = tag.as_bytes().to_vec();
        u16s(&mut out, &[offset]);
        out
    };
    let features: Vec<Vec<u8>> = tags
        .iter()
        .map(|tag| {
            let own = lookups.iter().enumerate().filter(|(_, own)| own.features.contains(tag));
            let own: Vec<i64> = own.map(|(k, _)| k as i64).collect();
            words(&[&[0], &counted(&own)[..]].concat())
        })
        .collect();
    let (offsets, data) = placed(2 + 6 * tags.len(), &features);
    let features = [
        words(&[tags.len() as i64]),
        tags.iter().zip(offsets).flat_map(|(tag, offset)| named(tag, offset)).collect(),
        data,
    ]
    .concat();
    let numbers: Vec<i64> = (0..tags.len() as i64).collect();
    let system = words(&[&[4, 0, 0, 0xFFFF], &counted(&numbers)[..]].concat());
    let scripts = [words(&[1]), named(tag, 8), system].concat();
    let all: Vec<Vec<u8>> = lookups.iter().map(|own| own.bytes(is_position)).collect();
    let (offsets, data) = placed(2 + 2 * all.len(), &all);
    let lookups = [words(&counted(&offsets)), data].concat();
    let places = [10, 10 + scripts.len(), 10 + scripts.len() + features.len()].map(|at| at as i64);
    [words(&[&[1, 0], &places[..]].concat()), scripts, features, lookups].concat()
}

impl Layout {
    /// The features that its lookups are for.
    pub fn tags(&self) -> Vec<&'static str> {
        self.substitutions.iter().chain(&self.positions).flat_map(|own| own.features.clone()).collect()
    }

    /// The kinds of its rules, and whether it has classes of glyphs.
    pub fn kinds(&self) -> Vec<String> {
        let mut all = Vec::new();
        for (name, lookups) in [("sub", &self.substitutions), ("pos", &self.positions)] {
            for own in lookups {
                let flag = if own.flag != 0 || own.set.is_some() {
                    format!("({})", own.flag)
                } else {
                    String::new()
                };
                let rules = own
                    .subtables
                    .iter()
                    .map(|own| own.to_string().split(' ').next().unwrap_or_default().to_string());
                let mut rules: Vec<String> = rules.collect();
                rules.dedup();
                if !rules.is_empty() {
                    all.push(format!("{name} {}{flag}", rules.join("+")));
                }
            }
        }
        all.sort();
        all.dedup();
        if self.has_classes {
            all.push("classes".to_string());
        }
        all
    }

    fn glyphs(&self) -> usize {
        1 + self.characters.len() + self.more
    }

    pub fn bytes(&self) -> Vec<u8> {
        let count = self.glyphs();
        let mut tables: Vec<(&str, Vec<u8>)> = Vec::new();
        let of_class = |all: &[i64], k: i64| {
            let own = all.iter().enumerate().filter(|(_, class)| **class == k);
            own.map(|(glyph, _)| glyph as Glyph).collect::<Vec<_>>()
        };
        if self.has_classes {
            let mut gdef = Table::of(&[1, 2]);
            gdef.part(classes(&(1..=4).map(|k| of_class(&self.classes, k)).collect::<Vec<_>>()));
            gdef.numbers.extend([0, 0]);
            gdef.part(classes(&(1..=3).map(|k| of_class(&self.mark_classes, k)).collect::<Vec<_>>()));
            let sets: Vec<Vec<u8>> = self.sets.iter().map(|set| coverage(set)).collect();
            let (offsets, data) = placed(4 + 4 * sets.len(), &sets);
            let mut own = words(&[1, sets.len() as i64]);
            u32s(&mut own, &offsets);
            own.extend(data);
            gdef.part(own);
            tables.push(("GDEF", gdef.bytes()));
        }
        if !self.substitutions.is_empty() {
            tables.push(("GSUB", table(self.tag, &self.substitutions, false)));
        }
        if !self.positions.is_empty() {
            tables.push(("GPOS", table(self.tag, &self.positions, true)));
        }
        let mut own: Vec<(u32, i64)> =
            self.characters.iter().enumerate().map(|(k, c)| (*c, k as i64 + 1)).collect();
        own.sort_unstable();
        let mut cmap = words(&[0, 1, 3, 10]);
        u32s(&mut cmap, &[12]);
        u16s(&mut cmap, &[12, 0]);
        u32s(&mut cmap, &[16 + 12 * own.len() as i64, 0, own.len() as i64]);
        own.iter().for_each(|&(c, glyph)| u32s(&mut cmap, &[c.into(), c.into(), glyph]));
        let mut head = vec![1, 0, 0, 0, 0, 0, 0x5F0F, 0x3CF5, 0, 1000];
        head.extend([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100, 200, 0, 8, 2, 0, 0]);
        let hhea = [1, 0, 800, -200, 0, 500, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, count as i64];
        let widths: Vec<i64> = (0..count).flat_map(|k| [self.widths[k], 0]).collect();
        tables.extend([
            ("cmap", cmap),
            ("head", words(&head)),
            ("hhea", words(&hhea)),
            ("hmtx", words(&widths)),
            ("maxp", words(&[0, 0x5000, count as i64])),
        ]);
        sfnt(&mut tables)
    }

    /// The same font with a part less, for each part that it can lose: a lookup, a subtable, a row, a qualifier, a class.
    pub fn smaller(&self) -> Vec<Layout> {
        let mut all = Vec::new();
        for is_position in [false, true] {
            let lookups = if is_position { &self.positions } else { &self.substitutions };
            let with = |own: Vec<Lookup>| {
                let mut new = self.clone();
                *(if is_position { &mut new.positions } else { &mut new.substitutions }) = own;
                new
            };
            if !lookups.is_empty() {
                all.push(with(Vec::new()));
            }
            for k in 0..lookups.len() {
                let change = |f: &dyn Fn(&mut Lookup)| {
                    let mut own = lookups.clone();
                    f(&mut own[k]);
                    with(own)
                };
                // the numbers of the others stay, for contexts know them
                if k + 1 == lookups.len() {
                    all.push(with(lookups[..k].to_vec()));
                }
                let own = &lookups[k];
                if !own.features.is_empty() {
                    all.push(change(&|own| own.features.clear()));
                }
                (0..own.subtables.len()).for_each(|n| all.push(change(&|own| drop(own.subtables.remove(n)))));
                if own.flag != 0 {
                    all.push(change(&|own| own.flag = 0));
                }
                if own.set.is_some() {
                    all.push(change(&|own| own.set = None));
                }
                if own.is_extension {
                    all.push(change(&|own| own.is_extension = false));
                }
                for (n, rules) in own.subtables.iter().enumerate() {
                    for new in rules.smaller() {
                        all.push(change(&|own| own.subtables[n] = new.clone()));
                    }
                }
            }
        }
        if self.has_classes {
            all.push(Layout { has_classes: false, ..self.clone() });
            for k in 0..self.glyphs() {
                for which in 0..2 {
                    let mut new = self.clone();
                    let own = if which == 0 { &mut new.classes } else { &mut new.mark_classes };
                    if own[k] != 0 && (which == 1 || own[k] != 1) {
                        own[k] = i64::from(which == 0);
                        all.push(new);
                    }
                }
            }
        }
        all
    }
}

/// A list with one element less, for each of them.
fn without<T: Clone>(all: &[T], least: usize) -> Vec<Vec<T>> {
    if all.len() <= least {
        return Vec::new();
    }
    (0..all.len()).map(|k| [&all[..k], &all[k + 1..]].concat()).collect()
}

impl Rules {
    fn smaller(&self) -> Vec<Rules> {
        match self {
            Rules::Single(all) => without(all, 1).into_iter().map(Rules::Single).collect(),
            Rules::Multiple(all) => {
                let mut out: Vec<Rules> = without(all, 1).into_iter().map(Rules::Multiple).collect();
                for (k, (_, to)) in all.iter().enumerate() {
                    for new in without(to, 1) {
                        let mut own = all.clone();
                        own[k].1 = new;
                        out.push(Rules::Multiple(own));
                    }
                }
                out
            }
            Rules::Alternate(all) => without(all, 1).into_iter().map(Rules::Alternate).collect(),
            Rules::Ligature(all) => {
                let mut out: Vec<Rules> = without(all, 1).into_iter().map(Rules::Ligature).collect();
                for (k, (from, _)) in all.iter().enumerate() {
                    for new in without(from, 1) {
                        let mut own = all.clone();
                        own[k].0 = new;
                        out.push(Rules::Ligature(own));
                    }
                }
                out
            }
            Rules::Context { format, is_chained, sequences } => {
                let new = |format: i64, sequences: Vec<Sequence>| Rules::Context {
                    format,
                    is_chained: *is_chained,
                    sequences,
                };
                let mut out: Vec<Rules> =
                    without(sequences, 1).into_iter().map(|own| new(*format, own)).collect();
                if sequences.len() == 1 && *format != 3 {
                    out.push(new(3, sequences.clone()));
                }
                for (k, own) in sequences.iter().enumerate() {
                    let mut push = |changed: Sequence| {
                        let mut all = sequences.clone();
                        all[k] = changed;
                        out.push(new(*format, all));
                    };
                    without(&own.before, 0)
                        .into_iter()
                        .for_each(|before| push(Sequence { before, ..own.clone() }));
                    without(&own.after, 0)
                        .into_iter()
                        .for_each(|after| push(Sequence { after, ..own.clone() }));
                    without(&own.input, 1)
                        .into_iter()
                        .for_each(|input| push(Sequence { input, ..own.clone() }));
                    without(&own.does, 0).into_iter().for_each(|does| push(Sequence { does, ..own.clone() }));
                    for which in 0..3 {
                        let list = [&own.before, &own.input, &own.after][which];
                        for (n, glyphs) in list.iter().enumerate() {
                            for less in without(glyphs, 1) {
                                let mut changed = own.clone();
                                [&mut changed.before, &mut changed.input, &mut changed.after][which][n] =
                                    less;
                                push(changed);
                            }
                        }
                    }
                }
                out
            }
            Rules::Reverse { before, glyphs, after } => {
                let new = |before: &[Vec<Glyph>], glyphs: &[(Glyph, Glyph)], after: &[Vec<Glyph>]| {
                    Rules::Reverse { before: before.to_vec(), glyphs: glyphs.to_vec(), after: after.to_vec() }
                };
                let mut out: Vec<Rules> =
                    without(before, 0).iter().map(|own| new(own, glyphs, after)).collect();
                out.extend(without(after, 0).iter().map(|own| new(before, glyphs, own)));
                out.extend(without(glyphs, 1).iter().map(|own| new(before, own, after)));
                out
            }
            Rules::Adjust(all) => without(all, 1).into_iter().map(Rules::Adjust).collect(),
            Rules::Pair(all) => without(all, 1).into_iter().map(Rules::Pair).collect(),
            Rules::PairOfClasses { covers, first, second, values } => {
                let of = |covers: Vec<Glyph>| Rules::PairOfClasses {
                    covers,
                    first: first.clone(),
                    second: second.clone(),
                    values: values.clone(),
                };
                without(covers, 1).into_iter().map(of).collect()
            }
            Rules::Cursive(all) => without(all, 1).into_iter().map(Rules::Cursive).collect(),
            Rules::OnBase { is_mark, marks, bases } => {
                let new = |marks: Vec<_>, bases: Vec<_>| Rules::OnBase { is_mark: *is_mark, marks, bases };
                let mut out: Vec<Rules> =
                    without(marks, 1).into_iter().map(|own| new(own, bases.clone())).collect();
                out.extend(without(bases, 1).into_iter().map(|own| new(marks.clone(), own)));
                out
            }
            Rules::OnLigature { marks, ligatures } => {
                let new = |marks: Vec<_>, ligatures: Vec<_>| Rules::OnLigature { marks, ligatures };
                let mut out: Vec<Rules> =
                    without(marks, 1).into_iter().map(|own| new(own, ligatures.clone())).collect();
                out.extend(without(ligatures, 1).into_iter().map(|own| new(marks.clone(), own)));
                out
            }
        }
    }
}

/// What a font is made from.
struct Maker<'a> {
    r: &'a mut Random,
    glyphs: usize,
    /// The glyphs that are marks, and how many lookups there are.
    marks: Vec<Glyph>,
    lookups: usize,
}

impl Maker<'_> {
    fn glyph(&mut self) -> Glyph {
        1 + self.r.below(self.glyphs - 1) as Glyph
    }

    fn some(&mut self, most: usize) -> Vec<Glyph> {
        let count = 1 + self.r.below(most);
        let mut all: Vec<Glyph> = (0..count).map(|_| self.glyph()).collect();
        all.sort_unstable();
        all.dedup();
        all
    }

    fn sequence(&mut self, count: usize, most: usize) -> Vec<Vec<Glyph>> {
        (0..count).map(|_| self.some(most)).collect()
    }

    fn anchor(&mut self) -> Anchor {
        (self.r.signed(40) * 10, self.r.signed(40) * 10)
    }

    fn value(&mut self) -> Value {
        // the height of a line counts only in vertical text
        [(); 4].map(|()| if self.r.below(2) == 0 { 0 } else { self.r.signed(30) * 10 })
    }

    fn context(&mut self, is_chained: bool) -> Rules {
        let format = 1 + self.r.below(3) as i64;
        let count = if format == 3 { 1 } else { 1 + self.r.below(3) };
        // glyphs of one class are together in the second format
        let all = self.sequence(3, 5);
        let mut seen: Vec<Glyph> = Vec::new();
        let sorts: Vec<Vec<Glyph>> = all
            .into_iter()
            .map(|own| {
                let own: Vec<Glyph> = own.into_iter().filter(|glyph| !seen.contains(glyph)).collect();
                seen.extend(&own);
                own
            })
            .filter(|own| !own.is_empty())
            .collect();
        let sequences = (0..count)
            .map(|_| {
                let places = |maker: &mut Self, count: usize| match format {
                    1 => maker.sequence(count, 1),
                    2 => (0..count).map(|_| sorts[maker.r.below(sorts.len())].clone()).collect(),
                    _ => maker.sequence(count, 6),
                };
                let length = 1 + self.r.below(3);
                let input = places(self, length);
                let (before, after) = (self.r.below(3), self.r.below(3));
                let (before, after) = if is_chained { (before, after) } else { (0, 0) };
                let count = self.r.below(3);
                Sequence {
                    input,
                    before: places(self, before),
                    after: places(self, after),
                    does: (0..count)
                        .map(|_| (self.r.below(length) as u16, self.r.below(self.lookups) as u16))
                        .collect(),
                }
            })
            .collect();
        Rules::Context { format, is_chained, sequences }
    }

    fn substitution(&mut self, kind: usize) -> Rules {
        let count = 1 + self.r.below(4);
        match kind {
            1 => Rules::Single((0..count).map(|_| (self.glyph(), self.glyph())).collect()),
            2 => Rules::Multiple(
                (0..count)
                    .map(|_| {
                        let length = [0, 1, 2, 2, 2, 3, 3][self.r.below(7)];
                        (self.glyph(), (0..length).map(|_| self.glyph()).collect())
                    })
                    .collect(),
            ),
            3 => Rules::Alternate(
                (0..count).map(|_| (self.glyph(), vec![self.glyph(), self.glyph()])).collect(),
            ),
            4 => Rules::Ligature(
                (0..count)
                    .map(|_| {
                        let length = 1 + [1, 1, 1, 2, 2, 0][self.r.below(6)];
                        ((0..length).map(|_| self.glyph()).collect(), self.glyph())
                    })
                    .collect(),
            ),
            8 => {
                let (before, after) = (self.r.below(3), self.r.below(3));
                Rules::Reverse {
                    before: self.sequence(before, 6),
                    glyphs: (0..count).map(|_| (self.glyph(), self.glyph())).collect(),
                    after: self.sequence(after, 6),
                }
            }
            _ => self.context(kind == 6),
        }
    }

    fn marked(&mut self, classes: usize) -> Vec<(Glyph, usize, Anchor)> {
        let marks = self.marks.clone();
        marks.into_iter().map(|glyph| (glyph, self.r.below(classes), self.anchor())).collect()
    }

    fn anchors(&mut self, count: usize) -> Vec<Option<Anchor>> {
        (0..count).map(|_| (self.r.below(8) > 0).then(|| self.anchor())).collect()
    }

    fn position(&mut self, kind: usize) -> Rules {
        let count = 1 + self.r.below(6);
        let classes = 1 + self.r.below(2);
        match kind {
            1 => Rules::Adjust((0..count).map(|_| (self.glyph(), self.value())).collect()),
            2 if self.r.below(2) == 0 => {
                let second = self.r.below(2) == 0;
                let pair = |maker: &mut Self| {
                    (maker.glyph(), maker.glyph(), maker.value(), if second { maker.value() } else { [0; 4] })
                };
                Rules::Pair((0..3 * count).map(|_| pair(self)).collect())
            }
            2 => {
                let second = self.r.below(2) == 0;
                let value = |maker: &mut Self| (maker.value(), if second { maker.value() } else { [0; 4] });
                let values = (0..3).map(|_| (0..3).map(|_| value(self)).collect()).collect();
                let first = self.sequence(2, 5);
                let covers = [first.concat(), self.some(3)].concat();
                Rules::PairOfClasses { covers, first, second: self.sequence(2, 5), values }
            }
            3 => {
                let at = |maker: &mut Self| (maker.r.below(5) > 0).then(|| maker.anchor());
                Rules::Cursive((0..2 * count).map(|_| (self.glyph(), at(self), at(self))).collect())
            }
            4 | 6 => {
                let marks = self.marked(classes);
                let own = self.marks.clone();
                let bases = if kind == 6 { own } else { self.some(16) };
                let bases = bases.into_iter().map(|glyph| (glyph, self.anchors(classes))).collect();
                Rules::OnBase { is_mark: kind == 6, marks, bases }
            }
            5 => {
                let marks = self.marked(classes);
                let ligatures = self.some(16).into_iter().map(|glyph| {
                    let parts = 1 + self.r.below(4);
                    (glyph, (0..parts).map(|_| self.anchors(classes)).collect())
                });
                Rules::OnLigature { marks, ligatures: ligatures.collect() }
            }
            _ => self.context(kind == 8),
        }
    }

    fn lookup(&mut self, is_position: bool, sets: usize, tags: &[&'static str]) -> Lookup {
        let kind = if is_position {
            [1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 8][self.r.below(13)]
        } else {
            [1, 2, 2, 2, 3, 4, 4, 4, 4, 5, 6, 6, 8][self.r.below(13)]
        };
        let subtables = (0..1 + self.r.below(2))
            .map(|_| if is_position { self.position(kind) } else { self.substitution(kind) })
            .collect();
        let mut flag = [0, 0, 0, 8, 8, 2, 4, 0x100, 0x200][self.r.below(9)];
        if is_position && self.r.below(3) == 0 {
            flag |= 1;
        }
        let set = (flag & !1 == 0 && sets > 0 && self.r.below(4) == 0).then(|| self.r.below(sets));
        let mut features = Vec::new();
        for _ in 0..[0, 1, 1, 1, 1, 2][self.r.below(6)] {
            let tag = tags[self.r.below(tags.len())];
            if !features.contains(&tag) {
                features.push(tag);
            }
        }
        Lookup { features, flag, set, is_extension: self.r.below(8) == 0, subtables }
    }
}

/// A font for a script.
pub fn layout(r: &mut Random, script: &Script) -> Layout {
    let characters: Vec<u32> = [script.letters, script.marks, &OTHERS].concat();
    let more = 12;
    let glyphs = 1 + characters.len() + more;
    let first_mark = 1 + script.letters.len();
    let is_mark = |k: usize| (first_mark..first_mark + script.marks.len()).contains(&k);
    let has_classes = r.below(8) > 0;
    let classes: Vec<i64> = (0..glyphs)
        .map(|k| match k {
            0 => 0,
            _ if r.below(12) == 0 => r.below(5) as i64,
            _ if is_mark(k) => 3,
            _ if k > characters.len() => [1, 2, 2, 3][r.below(4)],
            _ => 1,
        })
        .collect();
    let mark_classes = (0..glyphs).map(|k| if classes[k] == 3 { r.below(3) as i64 } else { 0 }).collect();
    let marks: Vec<Glyph> =
        (1..glyphs).filter(|&k| is_mark(k) || classes[k] == 3).map(|k| k as Glyph).collect();
    let sets: Vec<Vec<Glyph>> = (0..r.below(3))
        .map(|_| marks.iter().copied().filter(|_| r.below(2) == 0).collect::<Vec<Glyph>>())
        .filter(|set| !set.is_empty())
        .collect();
    let of = |r: &mut Random, is_position: bool| -> Vec<Lookup> {
        let count = r.below(7);
        let mut maker = Maker { r, glyphs, marks: marks.clone(), lookups: count.max(1) };
        let tags = if is_position { script.positions } else { script.substitutions };
        (0..count)
            .map(|_| maker.lookup(is_position, if has_classes { sets.len() } else { 0 }, tags))
            .collect()
    };
    let substitutions = of(r, false);
    let positions = of(r, true);
    let widths =
        (0..glyphs).map(|k| if is_mark(k) && r.below(2) == 0 { 0 } else { 100 + 10 * k as i64 }).collect();
    Layout {
        characters,
        more,
        tag: script.tag,
        classes,
        mark_classes,
        has_classes,
        sets,
        substitutions,
        positions,
        widths,
    }
}

fn names(places: &[Vec<Glyph>]) -> String {
    let one = |glyphs: &Vec<Glyph>| glyphs.iter().map(Glyph::to_string).collect::<Vec<_>>().join("/");
    places.iter().map(one).collect::<Vec<_>>().join(" ")
}

impl fmt::Display for Rules {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let list = |glyphs: &[Glyph]| glyphs.iter().map(Glyph::to_string).collect::<Vec<_>>().join(" ");
        match self {
            Rules::Single(all) => write!(f, "single {all:?}"),
            Rules::Multiple(all) | Rules::Alternate(all) => {
                write!(f, "{}", if matches!(self, Rules::Multiple(_)) { "multiple" } else { "alternate" })?;
                all.iter().try_for_each(|(from, to)| write!(f, " ({from} → {})", list(to)))
            }
            Rules::Ligature(all) => {
                write!(f, "ligature")?;
                all.iter().try_for_each(|(from, to)| write!(f, " ({} → {to})", list(from)))
            }
            Rules::Context { format, sequences, .. } => {
                write!(f, "context {format}")?;
                sequences.iter().try_for_each(|own| {
                    let mut before = own.before.clone();
                    before.reverse();
                    write!(
                        f,
                        " ({} | {} | {}: {:?})",
                        names(&before),
                        names(&own.input),
                        names(&own.after),
                        own.does
                    )
                })
            }
            Rules::Reverse { before, glyphs, after } => {
                write!(f, "reverse {} | {glyphs:?} | {}", names(before), names(after))
            }
            Rules::Adjust(all) => write!(f, "adjust {all:?}"),
            Rules::Pair(all) => write!(f, "pair {all:?}"),
            Rules::PairOfClasses { covers, first, second, values } => {
                write!(
                    f,
                    "pair of classes {} | {} | {} {values:?}",
                    list(covers),
                    names(first),
                    names(second)
                )
            }
            Rules::Cursive(all) => write!(f, "cursive {all:?}"),
            Rules::OnBase { is_mark, marks, bases } => {
                write!(f, "on {} {marks:?} {bases:?}", if *is_mark { "marks" } else { "bases" })
            }
            Rules::OnLigature { marks, ligatures } => write!(f, "on ligatures {marks:?} {ligatures:?}"),
        }
    }
}

impl fmt::Display for Layout {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let classes = |all: &[i64]| {
            let own = all.iter().enumerate().filter(|(_, class)| **class != 0);
            own.map(|(glyph, class)| format!("{glyph}:{class}")).collect::<Vec<_>>().join(" ")
        };
        if self.has_classes {
            writeln!(f, "  classes {}", classes(&self.classes))?;
            writeln!(f, "  of marks {}, sets {:?}", classes(&self.mark_classes), self.sets)?;
        }
        for (name, lookups) in [("GSUB", &self.substitutions), ("GPOS", &self.positions)] {
            for (k, own) in lookups.iter().enumerate() {
                let set = own.set.map_or(String::new(), |set| format!(" set {set}"));
                write!(
                    f,
                    "  {name} {k} {} flag {}{set}{}:",
                    own.features.join("+"),
                    own.flag,
                    if own.is_extension { " ext" } else { "" }
                )?;
                own.subtables.iter().try_for_each(|rules| write!(f, " {rules};"))?;
                writeln!(f)?;
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    /// spec 064 FR6: a seed gives one font and always the same one; some hundred of them have every type of lookup of both tables; and a font that loses one part
    /// after the other has no rule in the end, so that the search for the smallest one ends.
    #[test]
    fn fonts_that_nobody_wrote_have_every_rule() {
        let mut found = BTreeSet::new();
        for seed in 0..200 {
            let font = layout(&mut Random::new(seed), &SCRIPTS[0]);
            assert_eq!(font, layout(&mut Random::new(seed), &SCRIPTS[0]));
            for (is_position, lookups) in [(false, &font.substitutions), (true, &font.positions)] {
                let rules = lookups.iter().flat_map(|own| &own.subtables);
                found.extend(rules.map(|own| (is_position, own.kind(is_position))));
            }
            let (mut font, mut count) = (font, 0);
            while let Some(less) = font.smaller().pop() {
                assert!(less != font && count < 1000, "{font}");
                (font, count) = (less, count + 1);
            }
            assert!(font.substitutions.is_empty() && font.positions.is_empty(), "{font}");
        }
        let all: BTreeSet<(bool, i64)> = [1, 2, 3, 4, 5, 6, 8]
            .iter()
            .map(|kind| (false, *kind))
            .chain((1..=8).map(|kind| (true, kind)))
            .collect();
        assert_eq!(found, all);
    }
}
