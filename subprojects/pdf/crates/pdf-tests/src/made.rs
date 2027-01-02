//! The documents that the examples of ISO 32000-2 are about (spec 006 FR17): a page with some fonts whose glyphs say by their picture which one they are.
//!
//! An example has the content of a page in `draws` and how large the page is in `size`, 9 by 6 where nothing says it. Both are multiples of 3, since Chromium shows a page with whole pixels, 4
//! for 3 units of it, and then makes them larger. `resources`, `fonts`, which are among them, `page` and `catalog` have more entries of these dictionaries as a file has them, and `objects`
//! more objects, which are numbered from 50 on. A content can use these fonts:
//!
//! - `/T` of type 3, `/S` of type TrueType, `/P` of type Type1 with a CFF font, `/C` with the characters of a TrueType font by their numbers, and `/K` with those of a CFF font.
//!
//! Glyph `n` of each is a square of one em with four fields, of which those are painted whose bits `n` has: 1 and 2 above, 4 and 8 below. So at size 2 a glyph is four squares of a page. Glyph 0,
//! which stands for what isn't there, has all four, and glyph 15 has none: it is a space. A simple font has the glyphs 1 to 14 at `a` to `n` and the space at 20 (hexadecimal), and all glyphs
//! are one em wide.
//!
//! An example changes a font by an object with its name: `"S": {"/Encoding": "/MacRomanEncoding"}` sets an entry of its dictionary, or takes it out with `null`; `"descriptor"` and, for a font by
//! numbers, `"descendant"` have such entries of these; `"cmap"` has the subtables of the program by platform and encoding, each with its codes and glyphs, `"names"` the names of its glyphs
//! from 1 on, `"numbers"` the characters by their numbers of a CFF font, `"advances"` how wide the program says that glyphs are, by their numbers, and `"em"` how many of its units are one em,
//! 1000 where nothing says it; the glyphs have the same numbers then and are smaller. `"map"` is what a CMap of its own says in place of `Identity-H`, for a font by numbers. `"stream"` has
//! entries of the program's stream, `"key"` the name that the descriptor has for it, `"tables"` more tables of a TrueType font and `"top"` more of the Top DICT of a CFF font, in hexadecimal
//! digits; `"wrapped"` puts a CFF font into an OpenType font, and `"by name"` makes that of `/K` one whose glyphs have names and no numbers.
//!
//! With `"asks": "text"` an example is about what its page says and not about how it looks.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use anyhow::{Context as _, Result, bail, ensure};
use serde_json::{Map, Value};

/// How many glyphs each font has, with the one that isn't there.
const GLYPHS: usize = 16;
const EM: i64 = 1000;

/// A dictionary with its values as a file has them, in their order.
#[derive(Clone, Default)]
struct Dictionary(Vec<(String, String)>);

impl Dictionary {
    fn of(entries: &[(&str, &str)]) -> Dictionary {
        Dictionary(entries.iter().map(|(key, value)| ((*key).into(), (*value).into())).collect())
    }

    fn set(&mut self, key: &str, value: impl Into<String>) {
        let value = value.into();
        match self.0.iter_mut().find(|(own, _)| own == key) {
            Some((_, old)) => *old = value,
            None => self.0.push((key.into(), value)),
        }
    }

    /// The changes that an example makes: each entry by its name behind a slash.
    fn change(&mut self, changes: &Map<String, Value>) -> Result<()> {
        for (key, value) in changes {
            let Some(key) = key.strip_prefix('/') else { continue };
            match value {
                Value::Null => self.0.retain(|(own, _)| own != key),
                Value::String(text) => self.set(key, text.clone()),
                _ => bail!("`/{key}` is a text or `null`"),
            }
        }
        Ok(())
    }

    fn write(&self) -> String {
        let inside: String = self.0.iter().map(|(key, value)| format!("/{key} {value}")).collect();
        format!("<<{inside}>>")
    }
}

/// The objects of a file by their numbers.
#[derive(Default)]
struct Objects(BTreeMap<usize, Vec<u8>>);

impl Objects {
    fn stream(&mut self, number: usize, mut entries: Dictionary, data: &[u8]) {
        entries.set("Length", data.len().to_string());
        let mut own = format!("{}\nstream\n", entries.write()).into_bytes();
        own.extend(data);
        own.extend(b"\nendstream");
        self.0.insert(number, own);
    }

    fn write(&self) -> Vec<u8> {
        let mut out = b"%PDF-2.0\n".to_vec();
        let last = self.0.keys().max().copied().unwrap_or_default();
        let mut table = format!("xref\n0 {}\n0000000000 65535 f \n", last + 1);
        for number in 1..=last {
            let Some(own) = self.0.get(&number) else {
                table += "0000000000 65535 f \n";
                continue;
            };
            let _ = writeln!(table, "{:010} 00000 n ", out.len());
            out.extend(format!("{number} 0 obj\n").bytes());
            out.extend(own);
            out.extend(b"\nendobj\n");
        }
        let start = out.len();
        out.extend(table.bytes());
        out.extend(
            format!("trailer\n<</Size {}/Root 1 0 R>>\nstartxref\n{start}\n%%EOF\n", last + 1).bytes(),
        );
        out
    }
}

/// How large the page of an example is.
pub fn size(example: &Value) -> Result<[usize; 2]> {
    let Some(size) = example.get("size") else { return Ok([9, 6]) };
    let size: [usize; 2] = serde_json::from_value(size.clone()).context("`size` has a width and a height")?;
    ensure!(
        size.iter().all(|side| (3..=300).contains(side) && side % 3 == 0),
        "the sides of a page are multiples of 3"
    );
    Ok(size)
}

/// Whether an example asks what a page says.
pub fn asks_text(example: &Value) -> bool {
    example.get("asks").is_some_and(|own| own == "text")
}

/// The file of an example.
pub fn file(example: &Value) -> Result<Vec<u8>> {
    let text = |name: &str| {
        example.get(name).map_or(Ok(""), |own| own.as_str().with_context(|| format!("`{name}` is a text")))
    };
    let known = [
        "asks",
        "draws",
        "size",
        "resources",
        "fonts",
        "page",
        "catalog",
        "objects",
        "T",
        "S",
        "P",
        "C",
        "K",
    ];
    let fields = example.as_object().context("an example is an object")?;
    if let Some(other) = fields.keys().find(|key| !known.contains(&key.as_str())) {
        bail!("no example has `{other}`: there are {}", known.join(", "));
    }
    let draws = text("draws")?;
    let [width, height] = size(example)?;
    let mut objects = Objects::default();
    let mut fonts = String::new();
    for (name, number) in [("T", 10), ("S", 15), ("P", 20), ("C", 25), ("K", 30)] {
        let changes = match example.get(name) {
            None => Map::new(),
            Some(Value::Object(changes)) => changes.clone(),
            Some(_) => bail!("`{name}` has the changes of a font"),
        };
        if changes.is_empty() && !draws.contains(&format!("/{name} ")) {
            continue;
        }
        font(name, number, &changes, &mut objects).with_context(|| format!("the font `{name}`"))?;
        let _ = write!(fonts, "/{name} {number} 0 R");
    }
    objects.0.insert(1, format!("<</Type/Catalog/Pages 2 0 R{}>>", text("catalog")?).into_bytes());
    objects.0.insert(2, b"<</Type/Pages/Kids[3 0 R]/Count 1>>".to_vec());
    let resources = format!("<</Font<<{fonts}{}>>{}>>", text("fonts")?, text("resources")?);
    let page = format!(
        "<</Type/Page/Parent 2 0 R/MediaBox[0 0 {width} {height}]/Contents 4 0 R/Resources{resources}{}>>",
        text("page")?
    );
    objects.0.insert(3, page.into_bytes());
    objects.stream(4, Dictionary::default(), draws.as_bytes());
    for (own, number) in example.get("objects").and_then(Value::as_array).into_iter().flatten().zip(50..) {
        let own = own.as_str().context("an object is a text")?;
        match own.split_once(" stream ") {
            None => drop(objects.0.insert(number, own.as_bytes().to_vec())),
            Some((entries, data)) => {
                let inside = entries
                    .strip_prefix("<<")
                    .and_then(|own| own.strip_suffix(">>"))
                    .context("a stream has a dictionary in front")?;
                let data = data.strip_suffix(" endstream").context("a stream has an end")?;
                let own = format!("<<{inside}/Length {}>>\nstream\n{data}\nendstream", data.len());
                objects.0.insert(number, own.into_bytes());
            }
        }
    }
    Ok(objects.write())
}

/// How wide the program of a font says that each glyph is.
fn advances_of(changes: &Map<String, Value>) -> Result<Vec<i64>> {
    let mut all = vec![EM; GLYPHS];
    if let Some(own) = changes.get("advances") {
        let own: BTreeMap<String, i64> =
            serde_json::from_value(own.clone()).context("`advances` has glyphs with their widths")?;
        for (glyph, width) in own {
            *all.get_mut(glyph.parse::<usize>()?).context("no such glyph")? = width;
        }
    }
    Ok(all)
}

/// How many units of the program of a font are one em.
fn em_of(changes: &Map<String, Value>) -> Result<i64> {
    changes.get("em").map_or(Ok(EM), |own| own.as_i64().context("`em` is a number"))
}

/// The names of the glyphs from 1 on.
fn names_of(changes: &Map<String, Value>) -> Result<Vec<String>> {
    match changes.get("names") {
        Some(own) => serde_json::from_value(own.clone()).context("`names` is a list"),
        None => Ok(('a'..='n').map(String::from).chain(["space".into()]).collect()),
    }
}

/// A font in the objects from a number on: itself, its descriptor, its program, and its descendant or its glyphs.
fn font(name: &str, number: usize, changes: &Map<String, Value>, objects: &mut Objects) -> Result<()> {
    let part = |key: &str| changes.get(key).and_then(Value::as_object).cloned().unwrap_or_default();
    let base = format!("/LEANWB+{name}");
    let widths = format!("[{}]", "1000 ".repeat(256).trim_end());
    let mut descriptor = Dictionary::of(&[
        ("Type", "/FontDescriptor"),
        ("FontName", &base),
        ("Flags", "32"),
        ("FontBBox", "[0 0 1000 1000]"),
        ("ItalicAngle", "0"),
        ("Ascent", "1000"),
        ("Descent", "0"),
        ("CapHeight", "1000"),
        ("StemV", "500"),
    ]);
    let simple = |subtype: &str| {
        let mut own = Dictionary::of(&[
            ("Type", "/Font"),
            ("Subtype", subtype),
            ("BaseFont", &base),
            ("FirstChar", "0"),
            ("LastChar", "255"),
            ("Widths", &widths),
            ("Encoding", "/WinAnsiEncoding"),
        ]);
        own.set("FontDescriptor", format!("{} 0 R", number + 1));
        own
    };
    let by_numbers = |subtype: &str| {
        let mut own = Dictionary::of(&[
            ("Type", "/Font"),
            ("Subtype", subtype),
            ("BaseFont", &base),
            ("CIDSystemInfo", "<</Registry(Adobe)/Ordering(Identity)/Supplement 0>>"),
            ("DW", "1000"),
        ]);
        own.set("FontDescriptor", format!("{} 0 R", number + 1));
        own
    };
    let composite = || {
        Dictionary::of(&[
            ("Type", "/Font"),
            ("Subtype", "/Type0"),
            ("BaseFont", &base),
            ("Encoding", "/Identity-H"),
            ("DescendantFonts", &format!("[{} 0 R]", number + 3)),
        ])
    };
    let (mut own, program, key) = match name {
        "T" => {
            let mut glyphs = String::new();
            for (i, name) in names_of(changes)?.iter().enumerate().take(GLYPHS - 1) {
                let fields: String =
                    fields(i + 1).iter().map(|[x, y]| format!("{x} {y} 500 500 re ")).collect();
                let draws = format!("1000 0 0 0 1000 1000 d1 {fields}f");
                objects.stream(100 + i, Dictionary::default(), draws.as_bytes());
                let _ = write!(glyphs, "/{name} {} 0 R", 100 + i);
            }
            let differences = "<</Differences[32/space 97/a/b/c/d/e/f/g/h/i/j/k/l/m/n]>>";
            let own = Dictionary::of(&[
                ("Type", "/Font"),
                ("Subtype", "/Type3"),
                ("FontBBox", "[0 0 1000 1000]"),
                ("FontMatrix", "[.001 0 0 .001 0 0]"),
                ("FirstChar", "0"),
                ("LastChar", "255"),
                ("Widths", &widths),
                ("Encoding", differences),
                ("CharProcs", &format!("<<{glyphs}>>")),
            ]);
            (own, None, "")
        }
        "S" => (simple("/TrueType"), Some(true_type(changes)?), "FontFile2"),
        "P" => (simple("/Type1"), Some(compact(changes, false)?), "FontFile3"),
        "C" | "K" => {
            let is_true_type = name == "C";
            let mut below = by_numbers(if is_true_type { "/CIDFontType2" } else { "/CIDFontType0" });
            if is_true_type {
                below.set("CIDToGIDMap", "/Identity");
            }
            below.change(&part("descendant"))?;
            objects.0.insert(number + 3, below.write().into_bytes());
            let program = if is_true_type { true_type(changes)? } else { compact(changes, true)? };
            let mut own = composite();
            if let Some(map) = changes.get("map") {
                let map = map.as_str().context("`map` is a text")?;
                let order = "<</Registry(Adobe)/Ordering(Identity)/Supplement 0>>";
                let head = format!(
                    "/CIDInit/ProcSet findresource begin 12 dict begin begincmap/CIDSystemInfo {order} def/CMapName/Own def/CMapType 1 def"
                );
                let body =
                    format!("{head} {map} endcmap CMapName currentdict/CMap defineresource pop end end");
                let mut entries =
                    Dictionary::of(&[("Type", "/CMap"), ("CMapName", "/Own"), ("CIDSystemInfo", order)]);
                if map.contains("/WMode 1 def") {
                    entries.set("WMode", "1");
                }
                objects.stream(number + 4, entries, body.as_bytes());
                own.set("Encoding", format!("{} 0 R", number + 4));
            }
            (own, Some(program), if is_true_type { "FontFile2" } else { "FontFile3" })
        }
        _ => bail!("no font `{name}`"),
    };
    if let Some(program) = program {
        let key = changes.get("key").and_then(Value::as_str).unwrap_or(key);
        descriptor.set(key, format!("{} 0 R", number + 2));
        descriptor.change(&part("descriptor"))?;
        objects.0.insert(number + 1, descriptor.write().into_bytes());
        let mut entries = Dictionary::default();
        match name {
            "P" => entries.set("Subtype", "/Type1C"),
            "K" => entries.set("Subtype", "/CIDFontType0C"),
            _ => entries.set("Length1", program.len().to_string()),
        }
        entries.change(&part("stream"))?;
        objects.stream(number + 2, entries, &program);
    }
    own.change(changes)?;
    objects.0.insert(number, own.write().into_bytes());
    Ok(())
}

/// The lower left corners of the fields that a glyph paints.
fn fields(glyph: usize) -> Vec<[i64; 2]> {
    let bits = match glyph {
        0 => 15,
        1..=14 => glyph,
        _ => 0,
    };
    [[0, 500], [500, 500], [0, 0], [500, 0]]
        .into_iter()
        .enumerate()
        .filter(|(i, _)| bits >> i & 1 == 1)
        .map(|(_, own)| own)
        .collect()
}

fn words(numbers: &[i64]) -> Vec<u8> {
    numbers.iter().flat_map(|n| (*n as u16).to_be_bytes()).collect()
}

fn bytes_of(digits: &str) -> Result<Vec<u8>> {
    let digits: Vec<char> = digits.chars().filter(|c| *c != ' ').collect();
    ensure!(digits.len() % 2 == 0, "half a byte too much");
    digits.chunks(2).map(|two| Ok(u8::from_str_radix(&two.iter().collect::<String>(), 16)?)).collect()
}

/// A TrueType font (ISO/IEC 14496-22): each field of a glyph is a contour of four points.
fn true_type(changes: &Map<String, Value>) -> Result<Vec<u8>> {
    let (mut glyf, mut loca) = (Vec::new(), vec![0]);
    for glyph in 0..GLYPHS {
        let fields = fields(glyph);
        let count = fields.len() as i64;
        if count == 0 {
            loca.push(glyf.len() as i64 / 2);
            continue;
        }
        glyf.extend(words(&[count, 0, 0, EM, EM]));
        glyf.extend(words(&(1..=count).map(|i| 4 * i - 1).collect::<Vec<_>>()));
        glyf.extend(words(&[0]));
        glyf.extend(vec![1; 4 * fields.len()]);
        let corners: Vec<[i64; 2]> = fields
            .iter()
            .flat_map(|[x, y]| [[*x, *y], [*x, y + 500], [x + 500, y + 500], [x + 500, *y]])
            .collect();
        for axis in 0..2 {
            let mut before = 0;
            for corner in &corners {
                glyf.extend(words(&[corner[axis] - before]));
                before = corner[axis];
            }
        }
        glyf.resize(glyf.len().next_multiple_of(4), 0);
        loca.push(glyf.len() as i64 / 2);
    }
    let maxp = words(&[1, 0, GLYPHS as i64, 16, 4, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]);
    sfnt(words(&[1, 0]), vec![("glyf", glyf), ("loca", words(&loca)), ("maxp", maxp)], changes)
}

/// A font of tables, with those that every font has.
fn sfnt(version: Vec<u8>, own: Vec<(&str, Vec<u8>)>, changes: &Map<String, Value>) -> Result<Vec<u8>> {
    let advances = advances_of(changes)?;
    let widest = advances.iter().max().copied().unwrap_or_default();
    let head = [
        words(&[1, 0, 1, 0, 0, 0, 0x5F0F, 0x3CF5, 3, em_of(changes)?]),
        vec![0; 16],
        words(&[0, 0, EM, EM, 0, 8, 2, 0, 0]),
    ]
    .concat();
    let hhea = words(&[1, 0, EM, 0, 0, widest, 0, 0, EM, 1, 0, 0, 0, 0, 0, 0, 0, GLYPHS as i64]);
    let hmtx = words(&advances.iter().flat_map(|width| [*width, 0]).collect::<Vec<_>>());
    let mut tables: BTreeMap<&str, Vec<u8>> = own.into_iter().collect();
    tables.extend([
        ("cmap", cmap(changes)?),
        ("head", head),
        ("hhea", hhea),
        ("hmtx", hmtx),
        ("post", post(changes)?),
    ]);
    for (tag, more) in changes.get("tables").and_then(Value::as_object).into_iter().flatten() {
        tables.insert(tag, bytes_of(more.as_str().context("a table has hexadecimal digits")?)?);
    }
    tables.retain(|_, own| !own.is_empty());
    let count = tables.len() as i64;
    let power = count.ilog2() as i64;
    let mut out = [version, words(&[count, 16 << power, power, 16 * count - (16 << power)])].concat();
    let mut place = 12 + 16 * tables.len();
    let mut data = Vec::new();
    for (tag, own) in &tables {
        let mut padded = own.clone();
        padded.resize(own.len().next_multiple_of(4), 0);
        let sum = padded.chunks(4).fold(0u32, |sum, four| {
            sum.wrapping_add(u32::from_be_bytes([four[0], four[1], four[2], four[3]]))
        });
        out.extend(tag.bytes());
        for number in [sum, place as u32, own.len() as u32] {
            out.extend(number.to_be_bytes());
        }
        place += padded.len();
        data.extend(padded);
    }
    out.extend(data);
    Ok(out)
}

/// `cmap`, with a subtable of format 4 for each that an example has, or of format 0 for the platform of the Macintosh.
fn cmap(changes: &Map<String, Value>) -> Result<Vec<u8>> {
    let all: Vec<(String, BTreeMap<String, usize>)> = match changes.get("cmap") {
        None => vec![(
            "3 1".into(),
            (1..GLYPHS - 1)
                .map(|i| (format!("{:02X}", 96 + i), i))
                .chain([("20".to_string(), GLYPHS - 1)])
                .collect(),
        )],
        Some(Value::Null) => return Ok(Vec::new()),
        Some(Value::Object(own)) => own
            .iter()
            .map(|(key, value)| Ok((key.clone(), serde_json::from_value(value.clone())?)))
            .collect::<Result<_>>()
            .context("`cmap` has subtables by platform and encoding")?,
        Some(_) => bail!("`cmap` has subtables by platform and encoding"),
    };
    let mut out = words(&[0, all.len() as i64]);
    let mut place = 4 + 8 * all.len();
    let mut data = Vec::new();
    for (key, codes) in &all {
        let [platform, encoding] = key.split(' ').map(str::parse).collect::<Result<Vec<i64>, _>>()?[..]
        else {
            bail!("`{key}` is a platform and an encoding")
        };
        let mut codes: Vec<(i64, i64)> = codes
            .iter()
            .map(|(code, glyph)| Ok((i64::from_str_radix(code, 16)?, *glyph as i64)))
            .collect::<Result<_>>()?;
        codes.sort_unstable();
        let own = if platform == 1 {
            let mut glyphs = vec![0u8; 256];
            for (code, glyph) in &codes {
                *glyphs.get_mut(*code as usize).context("a code of the Macintosh has one byte")? =
                    *glyph as u8;
            }
            [words(&[0, 262, 0]), glyphs].concat()
        } else {
            // A segment for each code, and the one that ends them.
            codes.push((0xFFFF, 0));
            let count = codes.len() as i64;
            let power = count.ilog2() as i64;
            let codes_of = || codes.iter().map(|(code, _)| *code);
            let deltas = codes.iter().map(|(code, glyph)| if *code == 0xFFFF { 1 } else { glyph - code });
            let mut all = vec![4, 16 + 8 * count, 0, 2 * count, 2 << power, power, 2 * count - (2 << power)];
            all.extend(codes_of());
            all.push(0);
            all.extend(codes_of());
            all.extend(deltas);
            all.extend(vec![0; codes.len()]);
            words(&all)
        };
        out.extend(words(&[platform, encoding, 0, place as i64]));
        place += own.len();
        data.extend(own);
    }
    out.extend(data);
    Ok(out)
}

/// `post`, with the names of the glyphs where an example gives some.
fn post(changes: &Map<String, Value>) -> Result<Vec<u8>> {
    let head = |format: i64| words(&[format, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    if !changes.contains_key("names") {
        return Ok(head(3));
    }
    let names = names_of(changes)?;
    let mut out = head(2);
    out.extend(words(&[GLYPHS as i64, 0]));
    out.extend(words(&(1..GLYPHS as i64).map(|i| 257 + i).collect::<Vec<_>>()));
    for i in 0..GLYPHS - 1 {
        let name = names.get(i).map_or("", String::as_str);
        out.push(u8::try_from(name.len())?);
        out.extend(name.bytes());
    }
    Ok(out)
}

/// A CFF font (Adobe Technical Note #5176), with its glyphs by name or, as one of a CIDFont, by number.
fn compact(changes: &Map<String, Value>, is_by_number: bool) -> Result<Vec<u8>> {
    let is_by_number = is_by_number && !changes.contains_key("by name");
    let more = bytes_of(
        changes.get("top").map_or(Ok(""), |own| own.as_str().context("`top` has hexadecimal digits"))?,
    )?;
    /// A number of five bytes, so that what stands behind it has its place before it is known.
    fn long(n: usize) -> Vec<u8> {
        [vec![29], (n as u32).to_be_bytes().to_vec()].concat()
    }
    fn index(items: &[Vec<u8>]) -> Vec<u8> {
        if items.is_empty() {
            return vec![0, 0];
        }
        let mut out = words(&[items.len() as i64]);
        out.push(2);
        let mut place = 1;
        out.extend(words(&[place]));
        for item in items {
            place += item.len() as i64;
            out.extend(words(&[place]));
        }
        out.extend(items.concat());
        out
    }
    let number = |n: i64| [vec![28], words(&[n])].concat();
    let advances = advances_of(changes)?;
    let glyph = |glyph: usize| {
        // A width that isn't the usual one stands in front of the first operator, as how much more it is than 0, `nominalWidthX`.
        let mut out = if advances[glyph] == EM { Vec::new() } else { number(advances[glyph]) };
        let mut at = [0, 0];
        for [x, y] in fields(glyph) {
            out.extend(
                [
                    number(x - at[0]),
                    number(y - at[1]),
                    vec![21],
                    number(500),
                    number(500),
                    number(-500),
                    vec![6],
                ]
                .concat(),
            );
            at = [x, y + 500];
        }
        out.push(14);
        out
    };
    let glyphs = index(&(0..GLYPHS).map(glyph).collect::<Vec<_>>());
    let names = names_of(changes)?;
    ensure!(names.len() == GLYPHS - 1, "a CFF font has {} names", GLYPHS - 1);
    // What is among the standard strings has its number there: the letters begin at 66, and a space is 1.
    let mut strings: Vec<Vec<u8>> = Vec::new();
    let mut string = |name: &str| -> i64 {
        match name.as_bytes() {
            b"space" => 1,
            [c @ b'a'..=b'z'] => i64::from(c - b'a') + 66,
            [c @ b'A'..=b'Z'] => i64::from(c - b'A') + 34,
            _ => {
                strings.push(name.as_bytes().to_vec());
                390 + strings.len() as i64
            }
        }
    };
    let charset: Vec<i64> = if is_by_number {
        match changes.get("numbers") {
            Some(own) => serde_json::from_value(own.clone()).context("`numbers` is a list")?,
            None => (1..GLYPHS as i64).collect(),
        }
    } else {
        names.iter().map(|name| string(name)).collect()
    };
    let charset = [vec![0], words(&charset)].concat();
    let order = is_by_number
        .then(|| [number(string("Adobe")), number(string("Identity")), number(0), vec![12, 30]].concat());
    // The codes of its own encoding, where an example has some: `"encoding": {"61": 1}`.
    let encoding = match changes.get("encoding") {
        None => None,
        Some(own) => {
            let codes: BTreeMap<String, usize> =
                serde_json::from_value(own.clone()).context("`encoding` has codes with their glyphs")?;
            let mut of = vec![0u8; codes.values().max().copied().unwrap_or_default()];
            for (code, glyph) in &codes {
                *of.get_mut(glyph.wrapping_sub(1)).context("a glyph of an encoding is one from 1 on")? =
                    u8::from_str_radix(code, 16)?;
            }
            Some([vec![0, u8::try_from(of.len())?], of].concat())
        }
    };
    let private = [number(EM), vec![20], number(0), vec![21]].concat();
    let strings = index(&strings);
    // `FontMatrix` in real numbers: a digit for each half of a byte, `E-` is C and the end F.
    let matrix = match em_of(changes)? {
        EM => Vec::new(),
        em => {
            let scale: Vec<u8> = format!("{}C6", 1_000_000 / em)
                .bytes()
                .map(|c| if c == b'C' { 12 } else { c - b'0' })
                .chain([15, 15])
                .collect();
            let scale = [vec![30], scale.as_chunks::<2>().0.iter().map(|two| two[0] << 4 | two[1]).collect()]
                .concat();
            [scale.clone(), vec![139, 139], scale, vec![139, 139, 12, 7]].concat()
        }
    };
    let top = |places: [usize; 6]| -> Vec<u8> {
        let [charset, encoding_at, glyphs, private_at, select, fonts] = places;
        let mut out = order.clone().unwrap_or_default();
        out.extend(&matrix);
        out.extend(&more);
        out.extend([long(charset), vec![15]].concat());
        if encoding.is_some() {
            out.extend([long(encoding_at), vec![16]].concat());
        }
        out.extend([long(glyphs), vec![17]].concat());
        if is_by_number {
            out.extend([long(select), vec![12, 37], long(fonts), vec![12, 36]].concat());
        } else {
            out.extend([long(private.len()), long(private_at), vec![18]].concat());
        }
        out
    };
    let head = [vec![1, 0, 4, 2], index(&[b"F".to_vec()])].concat();
    let start = head.len() + index(&[top([0; 6])]).len() + strings.len() + 2;
    let encoding_at = start + charset.len();
    let glyphs_at = encoding_at + encoding.as_ref().map_or(0, Vec::len);
    let private_at = glyphs_at + glyphs.len();
    let select = [vec![0], vec![0; GLYPHS]].concat();
    let select_at = private_at + private.len();
    let fonts_at = select_at + select.len();
    let fonts = index(&[[long(private.len()), long(private_at), vec![18]].concat()]);
    let top = index(&[top([start, encoding_at, glyphs_at, private_at, select_at, fonts_at])]);
    let mut out =
        [head, top, strings, vec![0, 0], charset, encoding.unwrap_or_default(), glyphs, private].concat();
    if is_by_number {
        out.extend([select, fonts].concat());
    }
    if changes.contains_key("wrapped") {
        return sfnt(
            b"OTTO".to_vec(),
            vec![("CFF ", out), ("maxp", words(&[0, 0x5000, GLYPHS as i64]))],
            changes,
        );
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use pdf_text::File;
    use serde_json::json;

    use super::*;

    /// spec 006 FR17: a glyph paints the fields whose bits its number has, and the one that isn't there paints all of them.
    #[test]
    fn a_glyph_says_its_number() {
        assert_eq!(fields(1), [[0, 500]]);
        assert_eq!(fields(10), [[500, 500], [500, 0]]);
        assert_eq!((fields(0).len(), fields(14).len(), fields(15).len()), (4, 3, 0));
    }

    /// spec 006 FR17: the file of an example has its fonts as they are changed, and another reader finds them.
    #[test]
    fn examples_are_files() {
        let example = json!({"draws": "BT /S 2 Tf (a) Tj /K 2 Tf <0001> Tj ET", "S": {"/Encoding": null, "/Widths": "[500]", "cmap": {"1 0": {"61": 3}}}, "objects": ["<</A 1>>", "<<>> stream q Q endstream"]});
        let file = file(&example).unwrap();
        let text = String::from_utf8_lossy(&file).into_owned();
        assert!(
            text.contains("/Widths [500]")
                && !text.contains("WinAnsiEncoding")
                && text.contains("51 0 obj\n<</Length 3>>\nstream\nq Q\nendstream")
        );
        assert!(File::read(file).is_ok());
        assert!(super::file(&json!({"draw": ""})).is_err());
        assert_eq!(size(&json!({"size": [3, 12]})).unwrap(), [3, 12]);
        assert!(size(&json!({"size": [3, 2]})).is_err());
    }
}
