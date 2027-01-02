//! The kinds of characters that chapter 3 of the Unicode Standard and UAX #15 define by other properties, as the suite `database` expects them (spec 061 FR1,
//! FR17): each worked out here from Unicode's own edition of the database in XML, by the definitions' numbers, and never from the library's answers.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result};

use crate::xml::{Runs, Ucd};

/// The value of a property at a code point, in runs that begin at a code point each.
fn at(runs: &Runs, c: u32) -> &str {
    let after = runs.partition_point(|(first, _)| *first <= c);
    after.checked_sub(1).map_or("", |i| runs[i].1.as_str())
}

/// The first code points of the Hangul syllables and how many there are (chapter 3, 3.12.2).
const S_BASE: u32 = 0xAC00;
const S_COUNT: u32 = 11172;

/// What the XML says of the properties that the definitions are made of.
struct Properties<'a> {
    runs: BTreeMap<&'static str, &'a Runs>,
}

const NAMES: [&str; 16] = [
    "gc", "hst", "VS", "ccc", "dm", "dt", "NFD_QC", "NFC_QC", "Gr_Ext", "NChar", "CWL", "CWU", "CWT", "CWCF",
    "CWCM", "CWKCF",
];

impl Properties<'_> {
    fn of(&self, name: &str, c: u32) -> &str {
        at(self.runs[name], c)
    }

    /// The mapping of a code point, as the code points of the XML's `dm`, or nothing where it is the code point itself.
    fn mapping(&self, c: u32) -> Vec<u32> {
        let dm = self.of("dm", c);
        if dm == "#" || dm.is_empty() {
            return Vec::new();
        }
        dm.split(' ').filter_map(|d| u32::from_str_radix(d, 16).ok()).collect()
    }

    /// The full decomposition, by canonical mappings only or by all of them (D68, D65), each applied again to what it gives.
    fn decompose(&self, c: u32, compatibility: bool, depth: u32) -> Vec<u32> {
        let mapping = self.mapping(c);
        if mapping.is_empty() || depth == 0 || (!compatibility && self.of("dt", c) != "can") {
            return vec![c];
        }
        mapping.into_iter().flat_map(|d| self.decompose(d, compatibility, depth - 1)).collect()
    }

    fn ccc(&self, c: u32) -> u32 {
        self.of("ccc", c).parse().unwrap_or(0)
    }

    /// The letters of the kinds of a code point, in the order in which the program writes them (`Unicode.Run.kindsOf`).
    fn kinds(&self, c: u32) -> String {
        let gc = self.of("gc", c);
        let is_mark = matches!(gc, "Mn" | "Mc" | "Me");
        // D50: every General_Category but separators of lines and paragraphs, controls, format characters, surrogates and unassigned ones; private use counts.
        let is_graphic = !matches!(gc, "Zl" | "Zp" | "Cc" | "Cf" | "Cs" | "Cn");
        let hst = self.of("hst", c);
        let is_starter = self.ccc(c) == 0;
        let mapping = self.mapping(c);
        let is_canonical = !mapping.is_empty() && self.of("dt", c) == "can";
        let is_expanding = is_canonical && mapping.len() > 1;
        let first_is_starter = mapping.first().is_some_and(|d| self.ccc(*d) == 0);
        // D10a: each code point has one of seven types. The separators of lines and paragraphs are format characters there, as table 2-3 has them.
        let is_noncharacter = self.of("NChar", c) == "Y";
        // D139 to D143: the program says by the mappings whether a character alone changes, and the file says so by five properties. What NFKC_Casefold maps to something else has the sixth.
        let changes = |name: &str| self.of(name, c) == "Y";
        // UAX #44, 5.7.3: the decomposition in full is in canonical order as it is, so it needs no marks to be exchanged.
        let is_ordered = [false, true].iter().all(|compatibility| {
            let classes: Vec<u32> =
                self.decompose(c, *compatibility, 20).iter().map(|d| self.ccc(*d)).collect();
            classes.windows(2).all(|pair| pair[1] == 0 || pair[0] <= pair[1])
        });
        let all: [(char, bool); 36] = [
            ('G', is_graphic),
            ('B', is_graphic && !is_mark),
            ('M', is_mark),
            ('N', gc == "Mn" || gc == "Me"),
            ('E', gc == "Me"),
            ('S', gc == "Mc"),
            ('J', is_mark || c == 0x200D || c == 0x200C),
            ('L', hst == "L"),
            ('V', hst == "V"),
            ('T', hst == "T"),
            ('Y', hst == "LV" || hst == "LVT"),
            (
                'A',
                is_graphic
                    && self.of("VS", c) != "Y"
                    && is_starter
                    && self.of("NFD_QC", c) == "Y"
                    && self.of("NFC_QC", c) == "Y",
            ),
            ('X', self.of("Gr_Ext", c) == "Y"),
            ('D', !mapping.is_empty()),
            ('C', self.decompose(c, false, 20) != [c]),
            // D66 is of the full decompositions: a canonical mapping to a character that is compatibility decomposable counts too (U+0385).
            ('K', self.decompose(c, true, 20) != self.decompose(c, false, 20)),
            ('F', (10..=199).contains(&self.ccc(c))),
            ('H', (S_BASE..S_BASE + S_COUNT).contains(&c)),
            ('U', is_canonical && mapping.len() == 1),
            ('P', is_expanding),
            ('R', is_expanding && is_starter && first_is_starter),
            ('Q', is_expanding && !(is_starter && first_is_starter)),
            ('g', is_graphic && gc != "Co"),
            ('f', matches!(gc, "Cf" | "Zl" | "Zp")),
            ('c', gc == "Cc"),
            ('p', gc == "Co"),
            ('s', gc == "Cs"),
            ('n', is_noncharacter),
            ('r', gc == "Cn" && !is_noncharacter),
            ('l', changes("CWL")),
            ('u', changes("CWU")),
            ('t', changes("CWT")),
            ('d', changes("CWCF")),
            ('m', changes("CWCM")),
            ('k', changes("CWKCF")),
            ('o', is_ordered),
        ];
        all.iter().filter(|(_, holds)| *holds).map(|(letter, _)| *letter).collect()
    }
}

/// The kinds of every code point, in runs, as the program is to answer `kinds`.
pub fn expected(ucd: &Ucd) -> Result<Runs> {
    let runs = NAMES
        .iter()
        .map(|name| Ok((*name, ucd.attributes.get(*name).with_context(|| format!("no {name} in the XML"))?)))
        .collect::<Result<BTreeMap<_, _>>>()?;
    let properties = Properties { runs };
    // The kinds can change only where a property does, or where a code point has a mapping of its own, whose code points differ.
    // The two joiners of D56 are a kind by themselves, whatever runs they are in.
    let mut starts: BTreeSet<u32> = BTreeSet::from([0, 0x200C, 0x200E]);
    for runs in properties.runs.values() {
        starts.extend(runs.iter().map(|(c, _)| *c));
    }
    let starts: Vec<u32> = starts.into_iter().collect();
    let mut found = Runs::new();
    for (i, start) in starts.iter().enumerate() {
        let end = starts.get(i + 1).copied().unwrap_or(0x11_0000);
        let is_per_code_point = !properties.mapping(*start).is_empty();
        let points: Vec<u32> = if is_per_code_point { (*start..end).collect() } else { vec![*start] };
        for c in points {
            let own = properties.kinds(c);
            if found.last().is_none_or(|(_, last)| *last != own) {
                found.push((c, own));
            }
        }
    }
    Ok(found)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 061 FR1: U+0385 has a canonical mapping to U+00A8 and U+0301, and U+00A8 a compatibility one, so it is canonical and compatibility decomposable (D69,
    /// D66); U+00C0 is only canonical decomposable, with a starter first.
    #[test]
    fn kinds_follow_the_full_decompositions() {
        let runs = |all: &[(u32, &str)]| all.iter().map(|(c, v)| (*c, v.to_string())).collect::<Runs>();
        let gc = runs(&[(0, "Lu")]);
        let zero = runs(&[(0, "0")]);
        let no = runs(&[(0, "N")]);
        let yes = runs(&[(0, "Y")]);
        let dm = runs(&[
            (0, "#"),
            (0xA8, "0020 0308"),
            (0xA9, "#"),
            (0xC0, "0041 0300"),
            (0xC1, "#"),
            (0x385, "00A8 0301"),
            (0x386, "#"),
        ]);
        let dt = runs(&[
            (0, "none"),
            (0xA8, "com"),
            (0xA9, "none"),
            (0xC0, "can"),
            (0xC1, "none"),
            (0x385, "can"),
            (0x386, "none"),
        ]);
        let hst = runs(&[(0, "NA")]);
        let p = Properties {
            runs: BTreeMap::from([
                ("gc", &gc),
                ("hst", &hst),
                ("VS", &no),
                ("ccc", &zero),
                ("dm", &dm),
                ("dt", &dt),
                ("NFD_QC", &yes),
                ("NFC_QC", &yes),
                ("Gr_Ext", &no),
                ("NChar", &no),
                ("CWL", &no),
                ("CWU", &no),
                ("CWT", &no),
                ("CWCF", &no),
                ("CWCM", &no),
                ("CWKCF", &no),
            ]),
        };
        assert_eq!(p.kinds(0x385), "GBADCKPRgo");
        assert_eq!(p.kinds(0xC0), "GBADCPRgo");
        assert_eq!(p.kinds(0xA8), "GBADKgo");
    }
}
