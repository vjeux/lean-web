//! The examples of `subprojects/fonts/tests/sentences/` (spec 064 FR6; spec 006 DEC-27), each a small font with a text and what a sentence of the pages about scripts gives for it. The files say how one is written.
//!
//! `cargo xtask differential fonts/sentences` asks the three pinned browsers for all of them and holds them to `browsers.txt` in the same folder, which has what each of them draws; `LEAN_WEB_WRITE_SENTENCES=1` has it written
//! anew, and somebody reads what has changed. The suite `fonts/sentences` holds our program to that file: where all three do the same it has to do that, too, and where they differ what the text says (spec 002 FR1). Where one browser differs from the other two in nothing but the heights, it is held to those two, in a slice of its own.
//! That one is WebKit, whose build for Linux has all glyphs of a line at one height (`of_webkit`), and the slice holds it to that, too.
//!
//! All three browsers shape with HarfBuzz, and the WebKit is the build for Linux. What they take from the system is pinned: HarfBuzz and FreeType for WebKit, and FreeType for Firefox. So they are three programs with one shaper. CoreText, with which Safari shapes
//! on Apple's systems, is not asked.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::process::ExitCode;
use std::time::Duration;

use anyhow::{Context as _, Result, bail, ensure};
use browsers::{Browser, Kind, Site};
use conformance::{Case, Compared, Given, Inputs, Limits, Outcome, Status, Suite, Verdict};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::engines::{Options, answer, sfnt, u32s};
use crate::made::words;

const FOLDER: &str = "subprojects/fonts/tests/sentences";

/// What the browsers draw, in the same folder.
const DRAWN: &str = "browsers.txt";

/// What a line of a file says stands behind this one: examples that a program had run on before they were written down.
const BEFORE: &str = "asked before";

/// The one font of the system that every browser is started with (`browsers::space`), as an example.
#[cfg(test)]
const SPACE: &str =
    "page none Zyyy DFLT ltr x=0020\n\nexample space\nfor none a/1\nglyphs x:250\ntext x\ngives width 250\n";

/// The side of the square that every glyph draws, and the units of an em.
const SIDE: f64 = 50.0;
const EM: f64 = 1000.0;

/// The cases of the rows of `docs/disagreements.md` about what the three browsers do each in its own way: each names an example and has what every browser draws for it.
const ROWS: &str = "tests/profiles/opentype-browsers";
const HEIGHTS: &str = "opentype-browsers/heights-of-a-line";
const SIZES: &str = "opentype-browsers/kerning-for-a-size";

const BROWSERS: [(&str, Kind); 3] =
    [("chromium", Kind::Chromium), ("firefox", Kind::Firefox), ("webkit", Kind::Webkit)];

/// A browser takes longer than another program to start, and more memory.
const FOR_A_BROWSER: Limits = Limits { steps: 0, time: Duration::from_secs(60), memory: 8_192 };

const PAGE: &str = include_str!("sentences.js");

/// A page of OpenType about a script, with what its examples are run with.
#[derive(Clone, Debug)]
struct Script {
    name: String,
    script: String,
    tag: String,
    direction: String,
    /// `x`, `y`, `m` and `n` with their characters, and the other names that an example can have.
    has: BTreeMap<String, String>,
}

impl Script {
    fn of(&self, name: &str) -> Result<&str> {
        Ok(self.has.get(name).with_context(|| format!("the page {} has no `{name}`", self.name))?)
    }
}

#[derive(Clone, Debug)]
struct Glyph {
    name: String,
    character: Option<u32>,
    width: i64,
    /// Its class in `GDEF`, if the example gives it one.
    class: Option<i64>,
}

/// A rule with its table, script, language and feature, and its words.
#[derive(Clone, Debug)]
struct Rule {
    table: String,
    script: String,
    language: Option<String>,
    feature: String,
    says: Vec<String>,
}

/// How far the pen goes, and the edges of all that is drawn, in pixels.
#[derive(Clone, Copy, Debug, PartialEq, Deserialize, Serialize)]
struct Seen {
    width: f64,
    #[serde(rename = "box")]
    edges: Option<[f64; 4]>,
}

impl Seen {
    /// The same in hundredths of a pixel, and without what an example does not ask for.
    fn rounded(self, has_box: bool) -> Seen {
        let round = |x: f64| (x * 100.0).round() / 100.0 + 0.0;
        Seen { width: round(self.width), edges: self.edges.filter(|_| has_box).map(|all| all.map(round)) }
    }

    /// Whether two are the same but for the heights.
    fn is_across(&self, other: &Seen) -> bool {
        let sides = |own: &Seen| own.edges.map(|[left, _, right, _]| [left, right]);
        self.width == other.width && sides(self) == sides(other)
    }

    fn show(&self) -> String {
        let edges = self.edges.map_or_else(String::new, |[a, b, c, d]| format!(" box {a} {b} {c} {d}"));
        format!("width {}{edges}", self.width)
    }
}

/// An example with the characters of one page.
#[derive(Clone, Debug)]
struct Example {
    name: String,
    page: Script,
    /// The sentences that it is about, `script-lao#features/4`.
    about: Vec<String>,
    /// Whether it is about something that the page leaves open, and then it gives what we do (`docs/open-points.md`).
    is_open: bool,
    glyphs: Vec<Glyph>,
    rules: Vec<Rule>,
    text: Vec<u32>,
    language: Option<String>,
    size: f64,
    features: Vec<(String, u32)>,
    gives: Seen,
    /// Whether a program had run on it before it was written down.
    is_known: bool,
}

fn padded(tag: &str) -> String {
    format!("{tag:<4}")
}

/// What an example is about: sentences, `for lao features/4`, or something that the page says nothing of, `open lao how wide it is`.
#[derive(Clone, Copy)]
enum About<'a> {
    Sentences(&'a str),
    Open,
}

/// The lines of one example, each by its first word.
type Lines<'a> = Vec<(&'a str, &'a str)>;

impl Example {
    /// `about` has sentences, or what the page leaves open.
    fn read(
        name: &str,
        lines: &Lines<'_>,
        page: &Script,
        about: About<'_>,
        is_known: bool,
    ) -> Result<Example> {
        let of = |word: &str| -> Vec<&str> {
            lines.iter().filter(|(own, _)| *own == word).map(|(_, rest)| *rest).collect()
        };
        let one = |word: &str| -> Result<&str> {
            of(word).first().copied().with_context(|| format!("{name} has no `{word}`"))
        };
        // one of another page has its whole address
        let whole = |own: &str| match own.contains('#') {
            true => own.to_string(),
            false => format!("script-{}#{own}", page.name),
        };
        let (about, is_open) = match about {
            About::Sentences(about) => (about.split_whitespace().map(whole).collect(), false),
            About::Open => (Vec::new(), true),
        };
        let character = |name: &str| -> Result<u32> {
            let code = if name.len() == 1 { page.of(name)? } else { name };
            u32::from_str_radix(code, 16).with_context(|| format!("`{name}` is no character"))
        };
        let glyph = |own: &str| -> Result<Glyph> {
            let parts: Vec<&str> = own.split(':').collect();
            let (named, rest) = parts.split_first().context("a glyph has a name")?;
            let (is_bare, rest) = match rest {
                ["-", rest @ ..] => (true, rest),
                _ => (false, rest),
            };
            let class = match rest.get(1) {
                None => None,
                Some(&"ligature") => Some(2),
                Some(&"mark") => Some(3),
                Some(other) => bail!("no class is called `{other}`"),
            };
            let width = rest.first().context("a glyph has a width")?.parse()?;
            let character = if is_bare { None } else { Some(character(named)?) };
            Ok(Glyph { name: named.to_string(), character, width, class })
        };
        let rule = |own: &str| -> Result<Rule> {
            let parts: Vec<&str> = own.split_whitespace().collect();
            let [table, place, feature, says @ ..] = &parts[..] else { bail!("`{own}` is no rule") };
            let (script, language) =
                place.split_once('/').map_or((*place, None), |(one, two)| (one, Some(two)));
            let script = if script == "own" { page.tag.as_str() } else { page.of(script)? };
            let language = language.map(|own| page.of(own)).transpose()?.map(padded);
            let says = says.iter().map(ToString::to_string).collect();
            Ok(Rule {
                table: table.to_string(),
                script: padded(script),
                language,
                feature: feature.to_string(),
                says,
            })
        };
        let (mut text, mut language, mut size, mut features) = (Vec::new(), None, EM, Vec::new());
        for word in one("text")?.split_whitespace() {
            match word.split_once('=') {
                None => text.push(character(word)?),
                Some(("lang", "own")) => language = Some(page.of("lang")?.to_string()),
                Some(("lang", other)) => language = Some(other.to_string()),
                Some(("size", own)) => size = own.parse()?,
                Some((tag, value)) => features.push((tag.to_string(), value.parse()?)),
            }
        }
        Ok(Example {
            name: name.to_string(),
            page: page.clone(),
            about,
            is_open,
            glyphs: one("glyphs")?.split_whitespace().map(glyph).collect::<Result<_>>()?,
            rules: of("rule").into_iter().map(rule).collect::<Result<_>>()?,
            text,
            language,
            size,
            features,
            gives: gives(one("gives")?)?,
            is_known,
        })
    }

    fn id(&self) -> String {
        format!("{}/{}", self.page.name, self.name)
    }
}

/// `width 500 box 0 0 50 50`
fn gives(line: &str) -> Result<Seen> {
    let parts: Vec<&str> = line.split_whitespace().collect();
    let number = |text: &str| text.parse::<f64>().with_context(|| format!("`{text}` is no number"));
    match &parts[..] {
        ["width", width] => Ok(Seen { width: number(width)?, edges: None }),
        ["width", width, "box", a, b, c, d] => {
            Ok(Seen { width: number(width)?, edges: Some([number(a)?, number(b)?, number(c)?, number(d)?]) })
        }
        _ => bail!("`{line}` says nothing"),
    }
}

/// The examples of a file, each once for every page that it is about, and its notes.
fn read(text: &str) -> Result<(Vec<Example>, Notes)> {
    let (mut pages, mut all): (Vec<Script>, Vec<Example>) = (Vec::new(), Vec::new());
    let mut notes = Notes::default();
    let mut open: Option<(String, Lines<'_>)> = None;
    let mut is_known = false;
    let end = std::iter::once("");
    for line in text.lines().chain(end).map(str::trim_end) {
        if line.starts_with('#') {
            continue;
        }
        let (word, rest) = line.split_once(' ').unwrap_or((line, ""));
        match (word, &mut open) {
            ("", _) => {
                let Some((name, lines)) = open.take() else { continue };
                for (word, about) in lines.iter().filter(|(word, _)| ["for", "open"].contains(word)) {
                    let (page, about) =
                        about.split_once(' ').context("a page with what it is about there")?;
                    let about = if *word == "for" { About::Sentences(about) } else { About::Open };
                    let page = pages.iter().find(|own| own.name == page);
                    let page = page.with_context(|| format!("{name} is about a page that is not there"))?;
                    all.push(
                        Example::read(&name, &lines, page, about, is_known).with_context(|| name.clone())?,
                    );
                }
            }
            ("page", None) => {
                let parts: Vec<&str> = rest.split_whitespace().collect();
                let [name, script, tag, direction, has @ ..] = &parts[..] else { bail!("`{line}`") };
                let has = has.iter().filter_map(|own| own.split_once('='));
                pages.push(Script {
                    name: name.to_string(),
                    script: script.to_string(),
                    tag: tag.to_string(),
                    direction: direction.to_string(),
                    has: has.map(|(a, b)| (a.to_string(), b.to_string())).collect(),
                });
            }
            ("without-heights", None) => {
                let (sentence, why) = rest.split_once(' ').context("a sentence with the reason")?;
                ensure!(each(sentence)?.len() == 1, "`{sentence}` is more than one sentence");
                notes.without_heights.insert(sentence.to_string(), why.to_string());
            }
            ("not-for", None) => {
                let mut parts = rest.splitn(3, ' ');
                let (Some(sentence), Some(example), Some(why)) = (parts.next(), parts.next(), parts.next())
                else {
                    bail!("`{line}` has no sentence, no example or no reason");
                };
                ensure!(each(sentence)?.len() == 1, "`{sentence}` is more than one sentence");
                notes.not_for.insert((sentence.to_string(), example.to_string()), why.to_string());
            }
            ("example", None) => open = Some((rest.to_string(), Vec::new())),
            ("for" | "open" | "glyphs" | "rule" | "text" | "gives", Some((_, lines))) => {
                lines.push((word, rest));
            }
            _ if line == BEFORE => is_known = true,
            _ => bail!("nobody knows what `{line}` says there"),
        }
    }
    let ids: BTreeSet<String> = all.iter().map(Example::id).collect();
    ensure!(ids.len() == all.len() && !all.is_empty(), "two examples have one name, or there is none");
    Ok((all, notes))
}

/// Numbers behind which parts stand, each with an offset in the place that waits for it.
#[derive(Default)]
struct Table {
    numbers: Vec<i64>,
    parts: Vec<(usize, Vec<u8>)>,
}

impl Table {
    fn of(numbers: &[i64]) -> Table {
        Table { numbers: numbers.to_vec(), parts: Vec::new() }
    }

    fn part(mut self, part: Option<Vec<u8>>) -> Table {
        self.parts.extend(part.map(|part| (self.numbers.len(), part)));
        self.numbers.push(0);
        self
    }

    fn bytes(mut self) -> Vec<u8> {
        let mut at = 2 * self.numbers.len() as i64;
        let mut data = Vec::new();
        for (place, part) in &self.parts {
            self.numbers[*place] = at;
            at += part.len() as i64;
            data.extend(part);
        }
        [words(&self.numbers), data].concat()
    }
}

fn coverage(glyphs: &[i64]) -> Option<Vec<u8>> {
    Some(words(&[&[1, glyphs.len() as i64], glyphs].concat()))
}

fn point(x: i64, y: i64) -> Vec<u8> {
    words(&[1, x, y])
}

/// A record under a tag in an array of such.
fn tagged(tag: &str, offset: usize) -> Vec<u8> {
    [tag.as_bytes(), &words(&[offset as i64])].concat()
}

impl Example {
    fn glyph(&self, name: &str) -> Result<i64> {
        let at = self.glyphs.iter().position(|own| own.name == name);
        Ok(at.with_context(|| format!("no glyph `{name}`"))? as i64 + 1)
    }

    /// A lookup for a rule: its type and its one subtable.
    fn lookup(&self, rule: &Rule) -> Result<(i64, Vec<u8>)> {
        let says: Vec<&str> = rule.says.iter().map(String::as_str).collect();
        let glyph = |name: &str| self.glyph(name);
        let number = |text: &str| text.parse::<i64>().with_context(|| format!("`{text}` is no number"));
        let made = |text: &str| -> Result<(Vec<i64>, i64)> {
            let (from, to) = text.split_once('>').with_context(|| format!("`{text}` makes nothing"))?;
            Ok((from.split('+').map(glyph).collect::<Result<_>>()?, glyph(to)?))
        };
        // a mark with its point, and what it goes on, whose points are a table of their own
        let on =
            |kind: i64, mark: &str, at: [&str; 2], other: &str, points: Vec<u8>| -> Result<(i64, Vec<u8>)> {
                let own = Table::of(&[1, 0]).part(Some(point(number(at[0])?, number(at[1])?))).bytes();
                let table = Table::of(&[1]).part(coverage(&[glyph(mark)?])).part(coverage(&[glyph(other)?]));
                let table = Table { numbers: [table.numbers, vec![1]].concat(), ..table };
                Ok((kind, table.part(Some(own)).part(Some(points)).bytes()))
            };
        match says[..] {
            ["single", own] => {
                let (from, to) = made(own)?;
                Ok((1, Table { numbers: vec![2], ..Table::default() }.part(coverage(&from)).with(&[1, to])))
            }
            ["ligature", own] => {
                let (from, to) = made(own)?;
                let rest = [&[to, from.len() as i64], &from[1..]].concat();
                let set = Table::of(&[1]).part(Some(words(&rest))).bytes();
                let table = Table::of(&[1]).part(coverage(&from[..1]));
                let table = Table { numbers: [table.numbers, vec![1]].concat(), ..table };
                Ok((4, table.part(Some(set)).bytes()))
            }
            ["adjust", own, x, y, advance] => {
                let value = [7, number(x)?, number(y)?, number(advance)?];
                Ok((1, Table::of(&[1]).part(coverage(&[glyph(own)?])).with(&value)))
            }
            ["device", own, size, more] => {
                let (size, more) = (number(size)?, number(more)?);
                let device = words(&[size, size, 3, more << 8]);
                let table = Table::of(&[1]).part(coverage(&[glyph(own)?]));
                let table = Table { numbers: [table.numbers, vec![0x40]].concat(), ..table };
                Ok((1, table.part(Some(device)).bytes()))
            }
            ["pair", first, second, x, y, advance] => {
                let set = words(&[1, glyph(second)?, number(x)?, number(y)?, number(advance)?]);
                let table = Table::of(&[1]).part(coverage(&[glyph(first)?]));
                let table = Table { numbers: [table.numbers, vec![7, 0, 1]].concat(), ..table };
                Ok((2, table.part(Some(set)).bytes()))
            }
            ["join", first, ex, ey, second, nx, ny] => {
                let mut rows = [
                    (glyph(first)?, None, Some(point(number(ex)?, number(ey)?))),
                    (glyph(second)?, Some(point(number(nx)?, number(ny)?)), None),
                ];
                rows.sort();
                let table = Table::of(&[1]).part(coverage(&rows.clone().map(|row| row.0)));
                let table = Table { numbers: [table.numbers, vec![2]].concat(), ..table };
                let add = |table: Table, (_, entry, exit)| table.part(entry).part(exit);
                Ok((3, rows.into_iter().fold(table, add).bytes()))
            }
            ["attach", mark, mx, my, base, x, y] => {
                let points = Table::of(&[1]).part(Some(point(number(x)?, number(y)?))).bytes();
                on(4, mark, [mx, my], base, points)
            }
            ["attach-mark", mark, mx, my, other, x, y] => {
                let points = Table::of(&[1]).part(Some(point(number(x)?, number(y)?))).bytes();
                on(6, mark, [mx, my], other, points)
            }
            ["parts", mark, mx, my, ligature, ref points @ ..] => {
                let own = points.chunks(2).map(|two| Ok(point(number(two[0])?, number(two[1])?)));
                let own: Vec<Vec<u8>> = own.collect::<Result<_>>()?;
                let table = Table::of(&[own.len() as i64]);
                let all = own.into_iter().fold(table, |table, point| table.part(Some(point))).bytes();
                on(5, mark, [mx, my], ligature, Table::of(&[1]).part(Some(all)).bytes())
            }
            _ => bail!("nobody knows the rule `{}`", rule.says.join(" ")),
        }
    }

    /// `GSUB` or `GPOS`, if the example has rules for it: the lookups in the order of the rules, and the features of each script and each of its languages.
    fn layout(&self, name: &str) -> Result<Option<Vec<u8>>> {
        let rules: Vec<&Rule> = self.rules.iter().filter(|rule| rule.table == name).collect();
        if rules.is_empty() {
            return Ok(None);
        }
        // a feature of a language is one of its own, with the numbers of its lookups
        let mut features: BTreeMap<(&str, &str, Option<&str>), Vec<i64>> = BTreeMap::new();
        for (k, rule) in rules.iter().enumerate() {
            let key = (rule.feature.as_str(), rule.script.as_str(), rule.language.as_deref());
            features.entry(key).or_default().push(k as i64);
        }
        let system = |script: &str, language: Option<&str>| {
            let own = features.keys().enumerate().filter(|(_, (_, s, l))| *s == script && *l == language);
            let own: Vec<i64> = own.map(|(k, _)| k as i64).collect();
            (!own.is_empty()).then(|| words(&[&[0, 0xFFFF, own.len() as i64], &own[..]].concat()))
        };
        let scripts: BTreeSet<&str> = rules.iter().map(|rule| rule.script.as_str()).collect();
        let list = |rows: Vec<(String, Vec<u8>)>| {
            let (mut out, mut data) = (words(&[rows.len() as i64]), Vec::new());
            let start = 2 + 6 * rows.len();
            for (tag, own) in rows {
                out.extend(tagged(&tag, start + data.len()));
                data.extend(own);
            }
            [out, data].concat()
        };
        let script = |script: &str| {
            let languages: BTreeSet<&str> =
                features.keys().filter(|own| own.1 == script).filter_map(|own| own.2).collect();
            let systems: Vec<Vec<u8>> =
                languages.iter().filter_map(|own| system(script, Some(own))).collect();
            let default = system(script, None).unwrap_or_default();
            let start = 4 + 6 * languages.len();
            let mut at = start + default.len();
            let mut out = words(&[if default.is_empty() { 0 } else { start as i64 }, languages.len() as i64]);
            for (tag, own) in languages.iter().zip(&systems) {
                out.extend(tagged(tag, at));
                at += own.len();
            }
            [out, default, systems.concat()].concat()
        };
        let scripts = list(scripts.into_iter().map(|own| (own.to_string(), script(own))).collect());
        let feature = |(key, own): (&(&str, &str, Option<&str>), &Vec<i64>)| {
            (key.0.to_string(), words(&[&[0, own.len() as i64], &own[..]].concat()))
        };
        let features = list(features.iter().map(feature).collect());
        let mut lookups = Table::of(&[rules.len() as i64]);
        for rule in &rules {
            let (kind, subtable) = self.lookup(rule).with_context(|| rule.says.join(" "))?;
            lookups = lookups.part(Some([words(&[kind, 0, 1, 8]), subtable].concat()));
        }
        let start = 10 + scripts.len() as i64;
        let head = words(&[1, 0, 10, start, start + features.len() as i64]);
        Ok(Some([head, scripts, features, lookups.bytes()].concat()))
    }

    /// The font, whose every glyph draws the same square. That for missing characters is as wide as an em.
    fn font(&self) -> Result<Vec<u8>> {
        let widths: Vec<i64> =
            std::iter::once(EM as i64).chain(self.glyphs.iter().map(|own| own.width)).collect();
        let (count, side) = (widths.len() as i64, SIDE as i64);
        let square =
            [words(&[1, 0, 0, side, side, 3, 0]), vec![1; 4], words(&[0, side, 0, -side, 0, 0, side, 0])];
        let square = square.concat();
        let places: Vec<i64> = (0..=count).map(|k| k * square.len() as i64 / 2).collect();
        let named = self.glyphs.iter().zip(1..);
        let mut own: Vec<(i64, i64)> =
            named.filter_map(|(glyph, k)| Some((i64::from(glyph.character?), k))).collect();
        own.sort_unstable();
        let (first, last) = (own[0].0, own[own.len() - 1].0);
        own.push((0xFFFF, 0));
        let n = own.len() as i64;
        let power = 1_i64 << (63 - n.leading_zeros());
        let search = [2 * n, 2 * power, i64::from(power.trailing_zeros()), 2 * (n - power)];
        let column = |f: &dyn Fn(&(i64, i64)) -> i64| own.iter().map(f).collect::<Vec<_>>();
        let cmap = words(
            &[
                &[0, 1, 3, 1, 0, 12, 4, 16 + 8 * n, 0][..],
                &search,
                &column(&|own| own.0),
                &[0],
                &column(&|own| own.0),
                &column(&|own| own.1 - own.0),
                &vec![0; own.len()],
            ]
            .concat(),
        );
        let (mut names, mut texts) = (words(&[0, 4, 6 + 12 * 4]), Vec::new());
        for (id, text) in [(1, "Sentence"), (2, "Regular"), (4, "Sentence Regular"), (6, "Sentence-Regular")]
        {
            let text: Vec<u8> = text.encode_utf16().flat_map(u16::to_be_bytes).collect();
            names.extend(words(&[3, 1, 0x409, id, text.len() as i64, texts.len() as i64]));
            texts.extend(text);
        }
        names.extend(texts);
        let os2 = [
            words(&[4, 500, 400, 5, 0, 650, 600, 0, 75, 650, 600, 0, 350, 50, 300, 0]),
            vec![0; 26],
            b"NONE".to_vec(),
            words(&[0x40, first, last, 800, -200, 0, 800, 200, 0, 1, 0, 0, 500, 700, 0, 32, 2]),
        ];
        let mut head = Vec::new();
        u32s(&mut head, &[0x10000, 0x10000, 0, 0x5F0F_3CF5]);
        head.extend(words(&[0, EM as i64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, side, side, 0, 8, 2, 0, 0]));
        let widest = widths.iter().max().copied().unwrap_or(0);
        let hhea = words(&[1, 0, 800, -200, 0, widest, 0, 0, side, 1, 0, 0, 0, 0, 0, 0, 0, count]);
        let mut post = Vec::new();
        u32s(&mut post, &[0x30000, 0, 0, 0, 0, 0, 0, 0]);
        let mut tables = vec![
            ("OS/2", os2.concat()),
            ("cmap", cmap),
            ("glyf", square.repeat(widths.len())),
            ("head", head),
            ("hhea", hhea),
            ("hmtx", words(&widths.iter().flat_map(|width| [*width, 0]).collect::<Vec<_>>())),
            ("loca", words(&places)),
            ("maxp", words(&[1, 0, count, 4, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0])),
            ("name", names),
            ("post", post),
        ];
        for name in ["GSUB", "GPOS"] {
            tables.extend(self.layout(name)?.map(|own| (name, own)));
        }
        if self.glyphs.iter().any(|own| own.class.is_some()) {
            let classes: Vec<i64> = self.glyphs.iter().map(|own| own.class.unwrap_or(1)).collect();
            let classes = words(&[&[1, 1, classes.len() as i64], &classes[..]].concat());
            tables.push(("GDEF", [words(&[1, 0, 12, 0, 0, 0]), classes].concat()));
        }
        Ok(summed(sfnt(&mut tables)))
    }

    /// The question to a page of a browser.
    fn question(&self) -> Result<Value> {
        let text: String = self.text.iter().filter_map(|c| char::from_u32(*c)).collect();
        let features: Vec<String> =
            self.features.iter().map(|(tag, value)| format!("\"{tag}\" {value}")).collect();
        Ok(json!({
            "font": hexadecimal(&self.font()?), "text": text, "size": self.size, "language": self.language,
            "features": features.join(", "), "hasBox": self.gives.edges.is_some(),
        }))
    }

    /// The question to our program, which shapes by the pages.
    fn request(&self) -> Result<Value> {
        let features: Vec<Value> =
            self.features.iter().map(|(tag, value)| json!([tag, value, 0, null])).collect();
        let mut request = json!({
            "shape": self.text, "font": hexadecimal(&self.font()?), "client": "standard", "script": self.page.script,
            "direction": self.page.direction, "features": features,
        });
        if let Some(language) = &self.language {
            request["language"] = json!(language);
        }
        if self.size != EM {
            request["size"] = json!(self.size as u64);
        }
        Ok(request)
    }
}

impl Table {
    fn with(mut self, more: &[i64]) -> Vec<u8> {
        self.numbers.extend(more);
        self.bytes()
    }
}

/// A font with the sums of its tables and the numbers for a search in its directory, which browsers look at.
pub fn summed(mut font: Vec<u8>) -> Vec<u8> {
    let long =
        |font: &[u8], at: usize| u32::from_be_bytes([font[at], font[at + 1], font[at + 2], font[at + 3]]);
    let count = usize::from(font[4]) << 8 | usize::from(font[5]);
    let power = 1_usize << count.ilog2();
    let search = [16 * power, count.ilog2() as usize, 16 * (count - power)];
    font.splice(6..12, search.iter().flat_map(|n| (*n as u16).to_be_bytes()));
    for k in 0..count {
        let own = 12 + 16 * k;
        let (start, length) = (long(&font, own + 8) as usize, long(&font, own + 12) as usize);
        let end = start + length.next_multiple_of(4);
        let sum = (start..end).step_by(4).fold(0_u32, |sum, at| sum.wrapping_add(long(&font, at)));
        font.splice(own + 4..own + 8, sum.to_be_bytes());
    }
    font
}

fn hexadecimal(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

/// What the files say of single sentences, each with its reason.
#[derive(Default)]
struct Notes {
    /// Those that say nothing of heights: what is seen of them counts without these.
    without_heights: BTreeMap<String, String>,
    /// Those that an example is listed for and can't hold, for it asks for something else, too.
    not_for: BTreeMap<(String, String), String>,
}

impl Notes {
    /// Whether each is about something that is there.
    fn check(&self, examples: &[Example]) -> Result<()> {
        let mut about = BTreeSet::new();
        for example in examples {
            for one in example.about.iter().map(|about| each(about)).collect::<Result<Vec<_>>>()?.concat() {
                about.insert((one, example.name.clone()));
            }
        }
        for sentence in self.without_heights.keys() {
            ensure!(about.iter().any(|(own, _)| own == sentence), "no example is for {sentence}");
        }
        for own in self.not_for.keys() {
            ensure!(about.contains(own), "{} is not for {}", own.1, own.0);
        }
        Ok(())
    }
}

/// The examples of all files of the folder, and the notes there.
fn examples(root: &Path) -> Result<(Vec<Example>, Notes)> {
    let folder = root.join(FOLDER);
    let entries = std::fs::read_dir(&folder).with_context(|| format!("reading {}", folder.display()))?;
    let mut paths = entries.map(|entry| Ok(entry?.path())).collect::<Result<Vec<_>>>()?;
    paths.retain(|path| path.file_name().is_some_and(|name| name != DRAWN));
    paths.sort();
    let (mut all, mut notes) = (Vec::new(), Notes::default());
    for path in paths {
        let text = std::fs::read_to_string(&path)?;
        let (own, more) = read(&text).with_context(|| format!("in {}", path.display()))?;
        all.extend(own);
        notes.without_heights.extend(more.without_heights);
        notes.not_for.extend(more.not_for);
    }
    let ids: BTreeSet<String> = all.iter().map(Example::id).collect();
    ensure!(ids.len() == all.len(), "two examples of two files have one name");
    notes.check(&all)?;
    Ok((all, notes))
}

/// What the browsers do with an example, and with a sentence by the one of its examples that is farthest from it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Found {
    AsTheText,
    Different,
    AllOtherwise,
}

impl Found {
    fn of(seen: &[Seen], text: &Seen) -> Found {
        match seen.iter().all(|own| *own == seen[0]) {
            true if seen[0] == *text => Found::AsTheText,
            true => Found::AllOtherwise,
            false => Found::Different,
        }
    }

    fn says(self) -> &'static str {
        match self {
            Found::AsTheText => "as the text",
            Found::Different => "the browsers differ",
            Found::AllOtherwise => "all three otherwise",
        }
    }
}

/// `script-lao#features/2,4-6` as the names of its sentences.
fn each(about: &str) -> Result<Vec<String>> {
    let (section, own) = about.rsplit_once('/').with_context(|| format!("`{about}` is no sentence"))?;
    let own = crate::marks::numbers(own).with_context(|| format!("`{about}` is no sentence"))?;
    Ok(own.into_iter().map(|at| format!("{section}/{at}")).collect())
}

/// What an answer of our program draws, each glyph the same square. With `of_first` every glyph is at so many times the height of the leftmost one (`of_webkit`).
fn seen(said: &Value, size: f64, has_box: bool, of_first: Option<f64>) -> Result<Seen> {
    let glyphs = said["glyphs"].as_array().with_context(|| format!("no glyphs: {said}"))?;
    let number = |value: &Value| -> Result<f64> {
        let two: [f64; 2] = serde_json::from_value(value.clone())?;
        Ok(two[0] / two[1] * size / EM)
    };
    let side = SIDE * size / EM;
    let (mut width, mut edges, mut first) = (0.0, None::<[f64; 4]>, None);
    for glyph in glyphs {
        let (x, own) = (number(&glyph[3])?, number(&glyph[4])?);
        let first = *first.get_or_insert(own);
        let y = of_first.map_or(own, |times| times * first);
        width += number(&glyph[5])?;
        edges = Some(edges.map_or([x, y, x + side, y + side], |[a, b, c, d]| {
            [a.min(x), b.min(y), c.max(x + side), d.max(y + side)]
        }));
    }
    Ok(Seen { width, edges }.rounded(has_box))
}

/// How WebKit's build for Linux has the heights of a line: each glyph is at that of the leftmost one, and in text from left to right as far below the line as that one is above it.
fn of_webkit(direction: &str) -> f64 {
    if direction == "ltr" { -1.0 } else { 1.0 }
}

/// What the three browsers draw for an example, in the order of `BROWSERS`.
type Drawn = [Seen; 3];

/// A line for each example: `lao/two-vowels-above width 500`, or with what each browser draws where they differ, `… | chromium width 10 | firefox width 12 | webkit width 10`.
fn line(id: &str, drawn: &Drawn) -> String {
    if drawn.iter().all(|own| *own == drawn[0]) {
        return format!("{id} {}\n", drawn[0].show());
    }
    let each = BROWSERS.iter().zip(drawn).map(|((name, _), own)| format!(" | {name} {}", own.show()));
    format!("{id}{}\n", each.collect::<String>())
}

/// The file with these lines.
fn written(text: &str) -> Result<BTreeMap<String, Drawn>> {
    let mut all = BTreeMap::new();
    for line in text.lines().filter(|line| !line.starts_with('#') && !line.is_empty()) {
        let (id, said) = line.split_once(' ').with_context(|| format!("`{line}` says nothing"))?;
        let drawn = match said.strip_prefix("| ") {
            None => [gives(said)?; 3],
            Some(said) => {
                let each: Vec<Seen> = said
                    .split(" | ")
                    .zip(BROWSERS)
                    .map(|(own, (name, _))| {
                        let own = own.strip_prefix(name).and_then(|own| own.strip_prefix(' '));
                        gives(own.with_context(|| format!("`{line}` has no `{name}` in its place"))?)
                    })
                    .collect::<Result<_>>()?;
                each.try_into().ok().with_context(|| format!("`{line}` has not three browsers"))?
            }
        };
        ensure!(all.insert(id.to_string(), drawn).is_none(), "{id} has two lines");
    }
    Ok(all)
}

fn drawn(root: &Path) -> Result<BTreeMap<String, Drawn>> {
    let path = root.join(FOLDER).join(DRAWN);
    written(&std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?)
}

/// The answer that two browsers give when the third one differs from it in nothing but the heights.
fn but_for_heights(drawn: &Drawn) -> Option<Seen> {
    let of_two = drawn.iter().find(|own| drawn.iter().filter(|other| own == other).count() == 2)?;
    drawn.iter().all(|own| own.is_across(of_two)).then_some(*of_two)
}

/// What our program has to draw: what all three browsers do; where only the heights of one are others, what the other two do; and where they differ otherwise what the text says.
fn right(example: &Example, drawn: &Drawn) -> Seen {
    match Found::of(drawn, &example.gives) {
        Found::Different => but_for_heights(drawn).unwrap_or(example.gives),
        Found::AsTheText | Found::AllOtherwise => drawn[0],
    }
}

/// The slice of an example, the question to our program, and what it has to draw.
fn case_of(example: &Example, own: &Drawn) -> Result<Case> {
    let slice = match Found::of(own, &example.gives) {
        _ if example.is_open => "open",
        Found::AsTheText => "text",
        Found::AllOtherwise => "browsers",
        Found::Different if but_for_heights(own).is_some() => "heights",
        Found::Different => "differ",
    };
    // Where WebKit alone has other heights, it is held to its own way.
    let [.., webkit] = own;
    let webkit = but_for_heights(own).is_some().then_some(webkit);
    Ok(Case {
        id: format!("{slice}/{}", example.id()),
        request: example.request()?,
        expected: json!({
            "right": right(example, own), "webkit": webkit, "size": example.size,
            "of the first": of_webkit(&example.page.direction),
        }),
    })
}

/// The suite: our program on every example.
pub struct Sentences;

impl Suite for Sentences {
    fn name(&self) -> &str {
        "sentences"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let root = inputs.own().join("../../..");
        let (drawn, (examples, _)) = (drawn(&root)?, examples(&root)?);
        let ids: BTreeSet<String> = examples.iter().map(Example::id).collect();
        ensure!(drawn.keys().all(|id| ids.contains(id)), "{DRAWN} has an example that no file has");
        rows(&root, &examples, &drawn)?;
        let case = |example: &Example| {
            let id = example.id();
            case_of(example, drawn.get(&id).with_context(|| format!("no browser was asked for {id}"))?)
        };
        examples.iter().map(case).collect()
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        let compare = |name: &str, of_first: Option<f64>| -> Result<Option<String>> {
            let Some(right) = Option::<Seen>::deserialize(&case.expected[name])? else { return Ok(None) };
            let size = case.expected["size"].as_f64().context("no size")?;
            let own = seen(answer, size, right.edges.is_some(), of_first)?;
            Ok((own != right).then(|| format!("{} and not {}", own.show(), right.show())))
        };
        match (compare("right", None), compare("webkit", case.expected["of the first"].as_f64())) {
            (Ok(None), Ok(None)) => Verdict::pass(),
            (Ok(Some(why)), _) => Verdict::fail(format!("it draws {why}")),
            (_, Ok(Some(why))) => {
                Verdict::fail(format!("with the heights as WebKit has them it draws {why}"))
            }
            (Err(why), _) | (_, Err(why)) => Verdict::fail(format!("{why:#}")),
        }
    }
}

/// The cases of the rows, each held to its example and to what the browsers draw for that.
fn rows(root: &Path, examples: &[Example], drawn: &BTreeMap<String, Drawn>) -> Result<Vec<String>> {
    let folder = root.join(ROWS);
    let mut names = Vec::new();
    for entry in std::fs::read_dir(&folder).with_context(|| format!("reading {}", folder.display()))? {
        let path = entry?.path();
        let name = path.file_stem().unwrap_or_default().to_string_lossy().into_owned();
        let given = Given::read(&std::fs::read_to_string(&path)?).with_context(|| name.clone())?;
        let example = examples.iter().find(|own| own.id() == given.input);
        let example = example.with_context(|| format!("{name}: no example is called `{}`", given.input))?;
        row_is(&given, example, &drawn[&given.input]).with_context(|| name.clone())?;
        names.push(format!("{}/{name}", folder.file_name().unwrap_or_default().to_string_lossy()));
    }
    names.sort();
    Ok(names)
}

/// A case has what the text gives under `standard`, and what each browser draws under its name.
fn row_is(given: &Given, example: &Example, drawn: &Drawn) -> Result<()> {
    let mut right = BTreeMap::from([("standard".to_string(), vec![example.gives.show()])]);
    right.extend(BROWSERS.iter().zip(drawn).map(|((name, _), own)| (name.to_string(), vec![own.show()])));
    ensure!(given.gives == right, "it has {:?}, and that is {right:?}", given.gives);
    Ok(())
}

/// How the sentences stand, each by its examples, with the notes of those that say nothing of heights. An example that a program had run on before somebody wrote it down counts for none: whoever wrote it had seen an answer.
fn by_sentence(
    examples: &[Example],
    drawn: &BTreeMap<String, Drawn>,
    notes: &Notes,
) -> Result<BTreeMap<String, Found>> {
    let mut sentences: BTreeMap<String, Found> = BTreeMap::new();
    for example in examples.iter().filter(|example| !example.is_known) {
        let own =
            drawn.get(&example.id()).with_context(|| format!("no browser was asked for {}", example.id()))?;
        let found = Found::of(own, &example.gives);
        let are_across = own.iter().all(|one| one.is_across(&own[0]));
        for about in &example.about {
            for one in each(about)? {
                if notes.not_for.contains_key(&(one.clone(), example.name.clone())) {
                    continue;
                }
                // one that says nothing of heights goes by the width and by the left and right edges
                let found = match notes.without_heights.contains_key(&one) && are_across {
                    true if own[0].is_across(&example.gives) => Found::AsTheText,
                    true => Found::AllOtherwise,
                    false => found,
                };
                let of = sentences.entry(one).or_insert(found);
                *of = (*of).max(found);
            }
        }
    }
    Ok(sentences)
}

/// Every example in the three browsers, each held to its line.
fn run(options: &Options) -> Result<bool> {
    let (examples, notes) = examples(Path::new("."))?;
    let (harfbuzz, freetype) = (options.input("harfbuzz")?, options.input("freetype")?);
    let mut all: BTreeMap<String, Vec<Seen>> = BTreeMap::new();
    for (name, kind) in BROWSERS {
        let mut browser = Browser::new(kind, options.input(name)?, Site::new(PAGE), FOR_A_BROWSER)
            .with_text(kind, harfbuzz, freetype)?;
        for example in &examples {
            let question = example.question().with_context(|| example.id())?;
            match browser.ask::<Seen>(&question)? {
                Outcome::Answer(own) => {
                    all.entry(example.id()).or_default().push(own.rounded(example.gives.edges.is_some()));
                }
                other => bail!("{name} gives no answer to {}: {other:?}", example.id()),
            }
        }
        browser.has_its_libraries().with_context(|| format!("what {name} was asked with"))?;
    }
    let all: BTreeMap<String, Drawn> = all
        .into_iter()
        .map(|(id, own)| {
            Ok((id.clone(), own.try_into().ok().with_context(|| format!("{id} was not asked thrice"))?))
        })
        .collect::<Result<_>>()?;
    let writes = std::env::var_os("LEAN_WEB_WRITE_SENTENCES").is_some();
    let path = Path::new(FOLDER).join(DRAWN);
    if writes {
        let [chromium, firefox, webkit] = ["chromium", "firefox", "webkit"].map(|name| options.version(name));
        let head = format!(
            "# What Chromium {}, Firefox {} and build {} of WebKit draw for each example of the other files here. `LEAN_WEB_WRITE_SENTENCES=1 cargo xtask differential fonts/sentences` writes this, and nobody else. WebKit's build for\n# Linux has HarfBuzz {} and FreeType {} from our pinned sources here, and Firefox this FreeType; no browser sees a font of the machine.\n",
            chromium?,
            firefox?,
            webkit?,
            options.version("harfbuzz")?,
            options.version("freetype")?
        );
        let lines: String = examples.iter().map(|own| line(&own.id(), &all[&own.id()])).collect();
        std::fs::write(&path, head + &lines).with_context(|| format!("writing {}", path.display()))?;
    }
    let (known, mut wrong) = (drawn(Path::new("."))?, 0);
    for example in &examples {
        let id = example.id();
        if known.get(&id) != Some(&all[&id]) {
            wrong += 1;
            print!("{DRAWN} says something else: {}", line(&id, &all[&id]));
        }
    }
    // Our program stands beside them, and is held to what the suite holds it to.
    let (mut ours, mut differ, mut slices) = (options.ours(), 0, BTreeMap::<String, usize>::new());
    for example in &examples {
        let case = case_of(example, &all[&example.id()])?;
        let verdict = Sentences.judge(&case, &answer(ours.ask(&case.request)?)?);
        if verdict.status != Status::Pass {
            differ += 1;
            println!("ours, {}: {}", case.id, verdict.why);
        }
        *slices.entry(case.id.split('/').next().unwrap_or_default().to_string()).or_default() += 1;
    }
    let of = |slice: &str| slices.get(slice).copied().unwrap_or(0);
    // Where the browsers differ has its rows.
    ensure!(rows(Path::new("."), &examples, &all)? == [HEIGHTS, SIZES], "{ROWS} has another row");
    let known = [(HEIGHTS, of("heights")), (SIZES, of("differ"))];
    let compared = Compared::of(Path::new("."), (examples.len(), differ + wrong), known)?;
    println!("{} examples with our program: {}", examples.len(), compared.shown());
    compared.say()?;
    let sentences = by_sentence(&examples, &all, &notes)?;
    for (sentence, found) in &sentences {
        let note = notes
            .without_heights
            .get(sentence)
            .map_or_else(String::new, |why| format!(" (without the heights: {why})"));
        println!("{sentence}: {}{note}", found.says());
    }
    let count = |found: Found| sentences.values().filter(|own| **own == found).count();
    println!(
        "{} examples in three browsers, {wrong} other than {DRAWN} says. Of {} sentences {} are {}, {} are {}, and for {} {}",
        examples.len(),
        sentences.len(),
        count(Found::AsTheText),
        Found::AsTheText.says(),
        count(Found::AllOtherwise),
        Found::AllOtherwise.says(),
        count(Found::Different),
        Found::Different.says(),
    );
    let mut others = BTreeSet::new();
    for about in examples.iter().filter(|example| example.is_known).flat_map(|example| &example.about) {
        others.extend(each(about)?.into_iter().filter(|one| !sentences.contains_key(one)));
    }
    println!(
        "These {} count for nothing yet, for a program had run on all of their examples before they were written down: {others:?}",
        others.len()
    );
    Ok(wrong + differ == 0)
}

pub fn main(arguments: &[String]) -> ExitCode {
    match Options::of(arguments).and_then(|options| run(&options)) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(why) => {
            eprintln!("fonts-check compare sentences: {why:#}");
            ExitCode::from(2)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const FILE: &str = "# A file.\npage one Latn latn ltr x=0061 y=0062\npage two Laoo lao ltr x=0E81 y=0E82\n\nexample a-pair\nfor one a/1-2 b/3\nfor two a/1\nglyphs x:500 y:600 d:-:200:ligature\nrule GSUB own liga ligature x+y>d\ntext x y liga=0\ngives width 1100 box 0 0 550 50\n\nwithout-heights script-two#a/1 it says nothing of one\n\nasked before\n\nexample another\nfor one a/2\nglyphs x:500\ntext x size=20\ngives width 10\n";

    /// spec 064 FR6, spec 006 DEC-27: an example is for each of its pages with the characters of that one, and a line that nobody knows is refused.
    #[test]
    fn examples_of_sentences_are_read() {
        let (all, notes) = read(FILE).unwrap();
        let ids: Vec<String> = all.iter().map(Example::id).collect();
        assert_eq!(ids, ["one/a-pair", "two/a-pair", "one/another"]);
        assert_eq!(all[0].about, ["script-one#a/1-2", "script-one#b/3"]);
        assert_eq!((&all[1].text[..], all[1].features[0].1), (&[0xE81, 0xE82][..], 0));
        assert_eq!(all[0].gives, Seen { width: 1100.0, edges: Some([0.0, 0.0, 550.0, 50.0]) });
        assert!(!all[0].is_known && all[2].is_known && notes.without_heights.contains_key("script-two#a/1"));
        for (from, to) in [
            ("glyphs x:500 y", "glyph x:500 y"),
            ("text x y", "text x z"),
            ("for two a/1", "for three a/1"),
            (">d", ">e"),
            ("width 1100 box", "wide 1100 box"),
            ("example another\nfor one a/2", "example a-pair\nfor one a/2"),
        ] {
            let wrong = FILE.replacen(from, to, 1);
            assert!(
                read(&wrong)
                    .and_then(|(all, _)| all.iter().map(Example::font).collect::<Result<Vec<_>>>())
                    .is_err(),
                "{to}"
            );
        }
    }

    /// spec 004 FR6, FR20; spec 064 FR6: an answer that is another one in its width or in one edge is told apart, and the lines of the browsers come back as they were written.
    #[test]
    fn an_answer_of_a_browser_is_told_from_another_one() {
        let one = Seen { width: 500.0, edges: Some([0.0, 0.0, 350.0, 450.0]) };
        let wider = Seen { width: 501.0, ..one };
        let lower = Seen { edges: Some([0.0, 0.0, 350.0, 50.0]), ..one };
        let farther = Seen { edges: Some([0.0, 0.0, 351.0, 450.0]), ..one };
        assert_eq!(Found::of(&[one; 3], &one), Found::AsTheText);
        assert_eq!(Found::of(&[wider; 3], &one), Found::AllOtherwise);
        for other in [wider, lower, farther] {
            assert_eq!(Found::of(&[one, one, other], &one), Found::Different);
            assert_eq!(other.is_across(&one), other == lower);
            let drawn = [one, other, one];
            assert_eq!(written(&line("a/b", &drawn)).unwrap()["a/b"], drawn);
        }
        assert_eq!(written(&line("a/b", &[one; 3])).unwrap()["a/b"], [one; 3]);
        for wrong in [
            "a/b",
            "a/b wide 1",
            "a/b | chromium width 1 | firefox width 1",
            "a/b | firefox width 1 | chromium width 1 | webkit width 1",
            "a/b width 1\na/b width 1",
        ] {
            assert!(written(wrong).is_err(), "{wrong}");
        }
        // Our program has to do as all three, and where they differ as the text.
        let (all, _) = read(FILE).unwrap();
        assert_eq!(right(&all[0], &[wider; 3]), wider);
        assert_eq!(right(&all[0], &[wider, one, one]), all[0].gives);
        // Where only the heights of one are others, as the other two.
        for drawn in [[one, one, lower], [one, lower, one], [lower, one, one]] {
            assert_eq!(right(&all[0], &drawn), one);
        }
        assert_eq!(
            but_for_heights(&[one, lower, Seen { edges: Some([0.0, 0.0, 350.0, 99.0]), ..one }]),
            None
        );
    }

    /// spec 064 FR6, spec 004 FR20: in WebKit's build for Linux all glyphs of a line are at the height of the leftmost one, which is turned round in text from left to right.
    #[test]
    fn webkit_has_one_height_for_a_line() {
        let glyph = |x: i64, y: i64, advance: i64| json!([0, 1, 1, [x, 1], [y, 1], [advance, 1]]);
        let said = json!({ "glyphs": [glyph(0, 80, 500), glyph(500, 200, 600)] });
        let edges = |of_first: Option<f64>| seen(&said, 1000.0, true, of_first).unwrap().edges.unwrap();
        assert_eq!(edges(None), [0.0, 80.0, 550.0, 250.0]);
        assert_eq!(edges(Some(of_webkit("ltr"))), [0.0, -80.0, 550.0, -30.0]);
        assert_eq!(edges(Some(of_webkit("rtl"))), [0.0, 80.0, 550.0, 130.0]);
    }

    /// spec 064 FR6, spec 004 FR20: a case of a row has what the text gives and what each browser draws, and another number in one of them is found.
    #[test]
    fn rows_of_browsers_are_held_to_what_they_draw() {
        let (all, _) = read(FILE).unwrap();
        let wide = Seen { width: 12.0, edges: None };
        let drawn = [all[2].gives, wide, all[2].gives];
        let text = "# Why.\n\none/another\n\nstandard, chromium, webkit:\nwidth 10\nfirefox:\nwidth 12\n";
        assert!(row_is(&Given::read(text).unwrap(), &all[2], &drawn).is_ok());
        for (from, to) in
            [("width 10", "width 11"), ("width 12", "width 13"), (", webkit", ""), ("standard, ", "")]
        {
            let wrong = Given::read(&text.replacen(from, to, 1)).unwrap();
            assert!(row_is(&wrong, &all[2], &drawn).is_err(), "{to}");
        }
    }

    /// spec 064 FR22: what every browser finds as the system's only font is this one, whose glyph for a letter is that for missing characters.
    #[test]
    fn the_font_of_the_system_has_a_space() {
        let (own, _) = read(SPACE).unwrap();
        assert_eq!(own[0].font().unwrap(), browsers::space());
    }

    /// spec 064 FR6, spec 004 FR26: an example about what a page leaves open holds no sentence, and has to be as it says.
    #[test]
    fn what_a_page_leaves_open_holds_no_sentence() {
        let (all, _) = read(&FILE.replacen("for two a/1", "open two how wide it is", 1)).unwrap();
        assert!(all[1].is_open && all[1].about.is_empty() && !all[0].is_open);
        assert_eq!(right(&all[1], &[all[1].gives; 3]), all[1].gives);
    }

    /// spec 064 FR6, spec 006 DEC-27: a sentence stands by the one of its examples that is farthest from the text, and heights count unless a note says that it has none. One that somebody wrote with an answer in view counts for nothing.
    #[test]
    fn sentences_stand_by_their_examples() {
        let (all, notes) = read(FILE).unwrap();
        let seen = |width: f64, high: f64| Seen { width, edges: Some([0.0, 0.0, 550.0, high]) };
        let drawn = BTreeMap::from([
            ("one/a-pair".to_string(), [all[0].gives; 3]),
            ("two/a-pair".to_string(), [seen(900.0, 50.0), seen(900.0, 50.0), seen(900.0, 90.0)]),
            ("one/another".to_string(), [Seen { width: 12.0, edges: None }; 3]),
        ]);
        let of = |notes: &Notes| by_sentence(&all, &drawn, notes).unwrap();
        let found = of(&notes);
        assert_eq!(found["script-one#a/1"], Found::AsTheText);
        // The second example of this one was asked before, and says something else.
        assert_eq!(found["script-one#a/2"], Found::AsTheText);
        let (fresh, _) = read(&FILE.replacen("asked before\n\n", "", 1)).unwrap();
        let found_fresh = by_sentence(&fresh, &drawn, &notes).unwrap();
        assert_eq!(found_fresh["script-one#a/2"], Found::AllOtherwise);
        assert_eq!(found["script-two#a/1"], Found::AllOtherwise);
        assert_eq!(of(&Notes::default())["script-two#a/1"], Found::Different);
        // An example that asks for something else, too, doesn't count for the sentence of which a note says so, and a note about an example that isn't there is none.
        let with = |line: &str| read(&FILE.replacen("asked before\n\n", &format!("{line}\n\n"), 1)).unwrap();
        let (all, notes) = with("not-for script-one#a/2 another it asks for a size, too");
        notes.check(&all).unwrap();
        assert_eq!(by_sentence(&all, &drawn, &notes).unwrap()["script-one#a/2"], Found::AsTheText);
        for wrong in [
            "not-for script-one#a/2 no-example it asks for more",
            "not-for script-one#a/1 another it asks for more",
            "without-heights script-one#a/9 it has none",
        ] {
            let (all, notes) = with(wrong);
            assert!(notes.check(&all).is_err(), "{wrong}");
        }
    }
}
