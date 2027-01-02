//! The cases of `tests/profiles/opentype/` and `tests/profiles/cff/` (spec 004 FR20, FR26; spec 064 FR22): a small font for each row of `docs/disagreements.md` about a library that browsers draw with.
//! The suite `fonts/rows` holds our program to what each library does, in its slice `libraries`, and `cargo xtask differential fonts/rows` holds FreeType, skrifa and HarfBuzz to the same lines. The lines under
//! `standard` were written by our own program: in the slice `written-by-us` they only show that it has not changed, and say nothing of whether it does what the text says.
//!
//! The input is a line of JSON: the font in hexadecimal digits, what is asked, and of which glyph, at which size and at which place on the axes. What somebody gives is a line for each thing that there is
//! to say, so that two libraries with the same answer have the same lines; `nothing` stands for no answer.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::{Case, GIVEN, Given, Inputs, Suite, Verdict, Worker};
use serde::{Deserialize, Serialize};
use serde_json::{Map, Value, json};

use crate::colors::{self, Op};
use crate::engines::{Options, answer, freetype, harfbuzz, skrifa, worker};
use crate::hinting::path_of;
use crate::outlines::{array, number, of_freetype, of_path};
use crate::shaping;

/// The units of an em in the fonts that have pictures.
const EM: f64 = 1000.0;

/// The tag of a picture in PNG.
const PNG: &str = "png ";

const PROFILES: &str = "tests/profiles";
const TEXTS: [&str; 2] = ["opentype", "cff"];
const NOTHING: &str = "nothing";

/// What the text gives, as a case calls it.
const STANDARD: &str = "standard";

/// The slice of a suite for the lines under `standard` in `tests/profiles/`. Nobody but our own program gave them, so that they tell when an answer changes, and never that one is right (spec 002 FR12).
pub const OURS: &str = "written-by-us";

/// What is asked of a font.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
enum Kind {
    /// The outline of a glyph with its advance, in units of the font, and the place on the axes.
    Outline,
    /// The same after its instructions, in 64ths of a pixel.
    Fit,
    /// An embedded bitmap.
    Bitmap,
    /// The ascender, the descender and the gap between two lines.
    Lines,
    /// What `gasp` wants at a size.
    Gasp,
    /// A picture of `sbix`, or in PNG of `CBDT` with `color`: its size, and where its lower left corner is, in units of the font.
    Picture,
    /// The paints of a color glyph, in order, as a tree. A gradient is said by where (0, 0), (1000, 0) and (0, 1000) are on its line.
    Paint,
    /// The color of a color glyph at a point, in 255ths of sRGB.
    Colors,
    /// From where to where the edges of a glyph go, up and down, in units of the font: for us those of its stems, in the zones of the font, and for an engine the outline that it has hinted.
    Stems,
    /// The least heights of a formula in parentheses and of a large operator, which `MATH` says.
    Heights,
    /// The glyphs of a text: the character that each stands for, its place on the line in units of the font, and how far the pen goes on.
    Text,
}

/// How pixels are made, which a program can ask for.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
enum Draws {
    #[default]
    Black,
    Grays,
    Stripes,
    /// Stripes of a screen whose colors stand above each other.
    Lying,
}

/// A case: its font and what it asks.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Asked {
    asks: Kind,
    #[serde(default)]
    glyph: usize,
    /// A value in 65536ths for each axis that the font has, in its order, with the tag.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    axes: Vec<(String, i64)>,
    /// Pixels for an em.
    #[serde(default)]
    size: u64,
    /// Up and down, where these are others, which skrifa cannot be asked for.
    #[serde(default)]
    up: Option<u64>,
    /// The first of the glyphs that are fitted one after the other, of which the last one is asked about.
    #[serde(default)]
    from: Option<usize>,
    #[serde(default)]
    down: bool,
    #[serde(default)]
    color: bool,
    #[serde(default)]
    draws: Draws,
    /// A point in units of the font.
    #[serde(default)]
    at: [i64; 2],
    /// A text, and what is asked of it beside its characters, as `fonts/shaping` has it: its script and direction, and features for parts of it.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    text: Vec<u32>,
    #[serde(default, skip_serializing_if = "Map::is_empty")]
    how: Map<String, Value>,
    /// How many bytes of 0 stand behind the font.
    #[serde(default)]
    zeros: usize,
    font: String,
}

/// Who gives an answer. FreeType has two versions of its interpreter, of which 40 is the one without a number here.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Who {
    Standard,
    FreeType,
    FreeType35,
    HarfBuzz,
    Skrifa,
}

const ALL: [(&str, Who); 5] = [
    ("standard", Who::Standard),
    ("freetype", Who::FreeType),
    ("freetype-35", Who::FreeType35),
    ("harfbuzz", Who::HarfBuzz),
    ("skrifa", Who::Skrifa),
];

impl Who {
    fn of(name: &str) -> Result<Who> {
        let found = ALL.iter().find(|(own, _)| *own == name);
        Ok(found.with_context(|| format!("nobody is called {name}"))?.1)
    }

    /// The slice of the suite with the answers: what a library was asked for, or what our own program once gave for the text.
    fn slice(self) -> &'static str {
        if self == Who::Standard { OURS } else { "libraries" }
    }

    /// Whose numbers our program is asked for; HarfBuzz has its own only for lines.
    fn rounding(self, kind: Kind) -> Option<&'static str> {
        match self {
            Who::FreeType | Who::FreeType35 => Some("FreeType"),
            Who::Skrifa => Some("skrifa"),
            Who::HarfBuzz if kind == Kind::Lines => Some("HarfBuzz"),
            Who::Standard | Who::HarfBuzz => None,
        }
    }

    /// Whether the library has an answer to such a question at all.
    fn answers(self, asked: &Asked) -> bool {
        match (self, asked.asks) {
            (Who::Standard, _) => true,
            (who, Kind::Text) => who == Who::HarfBuzz,
            (Who::FreeType35, kind) => kind == Kind::Fit,
            (Who::HarfBuzz, kind) => !matches!(kind, Kind::Fit | Kind::Bitmap | Kind::Gasp | Kind::Stems),
            // colors are mixed by whoever draws with these two
            (_, Kind::Colors | Kind::Heights) => false,
            (Who::Skrifa, kind) => {
                kind != Kind::Gasp && !(kind == Kind::Bitmap && asked.down) && asked.up.is_none()
            }
            (Who::FreeType, _) => true,
        }
    }
}

impl Asked {
    /// The whole font in hexadecimal digits.
    fn digits(&self) -> String {
        self.font.clone() + &"00".repeat(self.zeros)
    }

    /// How a way to draw is called: for FreeType the number of its target, for skrifa its mode, and what `GETINFO` can tell a program.
    fn way(&self, who: Who) -> (&'static str, &'static str, Vec<&'static str>) {
        let (target, mode, mut how) = match self.draws {
            Draws::Black => ("2", "mono", vec![]),
            Draws::Grays => ("0", "normal+symmetric", vec!["stripes", "gray-stripes"]),
            Draws::Stripes => ("3", "lcd+symmetric", vec!["stripes"]),
            Draws::Lying => ("4", "vertical+symmetric", vec!["stripes", "vertical"]),
        };
        if who == Who::Skrifa && self.draws != Draws::Black {
            how.push("symmetric");
        }
        if who == Who::FreeType35 {
            how = if self.draws == Draws::Black { vec![] } else { vec!["gray"] };
        }
        (target, mode, how)
    }

    /// The request to our program.
    fn request(&self, who: Who) -> Value {
        let axes: Vec<Value> = self.axes.iter().map(|(tag, value)| json!([tag, value, 65536])).collect();
        let mut request = match self.asks {
            Kind::Outline => {
                json!({ "glyphs": [self.glyph], "size": [1, 1], "curved": who != Who::Standard })
            }
            Kind::Fit => {
                let version = if who == Who::FreeType35 { 35 } else { 40 };
                json!({ "fit": [self.first(), self.glyph], "size": [64 * self.size, 64 * self.up.unwrap_or(self.size)], "version": version, "how": self.way(who).2 })
            }
            Kind::Bitmap => {
                json!({ "said": if self.color { "colors" } else { "bitmap" }, "glyph": self.glyph, "size": self.size, "down": self.down })
            }
            Kind::Lines => json!({ "metrics": "all" }),
            Kind::Gasp => json!({ "said": "wanted", "size": self.size }),
            Kind::Picture => {
                let said = if self.color { "colors" } else { "picture" };
                json!({ "said": said, "glyph": self.glyph, "size": self.size })
            }
            Kind::Paint => json!({ "said": "painted", "glyph": self.glyph }),
            Kind::Colors => json!({ "said": "painted", "glyph": self.glyph, "points": [self.at] }),
            Kind::Stems => json!({ "said": "stems", "glyph": self.glyph, "size": self.size }),
            Kind::Heights => json!({ "said": "mathematics", "glyph": self.glyph }),
            Kind::Text => {
                let mut request = self.laid();
                request["client"] = json!(if who == Who::HarfBuzz { "harfbuzz" } else { "standard" });
                request
            }
        };
        request["font"] = json!(self.digits());
        if self.asks != Kind::Text {
            request["axes"] = json!(axes);
        }
        let names = match self.asks {
            Kind::Outline | Kind::Fit => Some("rounding"),
            Kind::Lines => Some("choice"),
            _ => None,
        };
        if let Some((name, rounding)) = names.zip(who.rounding(self.asks)) {
            request[name] = json!(rounding);
        }
        request
    }

    /// The text with all that is asked of it.
    fn laid(&self) -> Value {
        let mut request = self.how.clone();
        request.insert("shape".to_string(), json!(self.text));
        if !self.axes.is_empty() {
            request.insert("axes".to_string(), json!(self.axes));
        }
        Value::Object(request)
    }

    /// The first glyph that is fitted.
    fn first(&self) -> usize {
        self.from.unwrap_or(self.glyph)
    }

    /// The question to a library, about a font that stands at `path`.
    fn line(&self, who: Who, path: &str) -> String {
        let places = self.axes.iter().map(|(_, value)| value.to_string()).collect::<Vec<_>>().join(",");
        let (target, mode, _) = self.way(who);
        let (glyph, size) = (self.glyph, self.size);
        match self.asks {
            Kind::Outline => format!("outlines|{path}|{glyph}|1|{places}|"),
            Kind::Fit | Kind::Stems => {
                let (first, count) = (self.first(), glyph + 1 - self.first());
                // an axis from -1 to 1, so that its values are places as they are
                let normalized: Vec<String> =
                    self.axes.iter().map(|(_, value)| (value / 4).to_string()).collect();
                let normalized = normalized.join(",");
                let all = format!("hinted|{path}|{first}|{count}|{}", 64 * size);
                match who {
                    Who::Skrifa => format!("{all}|{mode}|{normalized}"),
                    _ => {
                        let version = if who == Who::FreeType35 { 35 } else { 40 };
                        let up = 64 * self.up.unwrap_or(size);
                        format!("{all}|{up}|{version}|{target}|{places}|{normalized}")
                    }
                }
            }
            Kind::Bitmap => format!("{path}|{size}|{}|{}", glyph + 1, u8::from(self.color)),
            Kind::Lines => format!("lines|{path}|{places}"),
            Kind::Gasp => format!("gasp|{path}|{size}"),
            Kind::Picture if who == Who::Skrifa => format!("{path}|{size}|{}|1", glyph + 1),
            Kind::Picture => format!("picture|{path}|{glyph}|{size}"),
            // an axis from -1 to 1, so that its values are places as they are
            Kind::Paint => {
                let places: Vec<String> =
                    self.axes.iter().map(|(_, value)| (value / 4).to_string()).collect();
                format!("paint|{path}|{glyph}|{}", places.join(","))
            }
            Kind::Colors => format!("color|{path}|{glyph}|{}|{}", self.at[0], self.at[1]),
            Kind::Heights => format!("math|{path}|0|{glyph}|0"),
            Kind::Text => {
                let mut request = self.laid();
                request["of"] = json!(path);
                shaping::question(&request, None)
            }
        }
    }
}

/// A number with at most two digits behind the point.
fn shown(x: f64) -> String {
    let text = format!("{:.2}", x + 0.0);
    let text = text.trim_end_matches('0').trim_end_matches('.');
    if text == "-0" { "0".to_string() } else { text.to_string() }
}

fn list(numbers: &[f64]) -> String {
    numbers.iter().map(|x| shown(*x)).collect::<Vec<_>>().join(" ")
}

/// A path: for each contour its first point, and the points of each line and curve, without a last line that only closes it.
fn contours(path: &[Vec<Vec<f64>>]) -> Vec<String> {
    let one = |contour: &Vec<Vec<f64>>| {
        let mut own = contour.clone();
        if own.len() > 1 && own[own.len() - 1] == own[0] {
            own.pop();
        }
        own.iter().map(|points| list(points)).collect::<Vec<_>>().join(", ")
    };
    path.iter().map(one).collect()
}

/// An advance and a path.
fn glyph(advance: Option<f64>, path: &[Vec<Vec<f64>>]) -> Vec<String> {
    let advance = advance.map_or("no advance".to_string(), |x| format!("advance {}", shown(x)));
    std::iter::once(advance).chain(contours(path)).collect()
}

/// Where a font is on its axes, if it has some, before what it gives.
fn at(place: &Value, mut rest: Vec<String>) -> Vec<String> {
    let all: Vec<String> = place.as_array().into_iter().flatten().map(Value::to_string).collect();
    if !all.is_empty() {
        rest.insert(0, format!("at {}", all.join(" ")));
    }
    rest
}

/// Points and the ends of contours in 64ths of a pixel, as a path.
fn walked(answer: &Value) -> Result<Vec<Vec<Vec<f64>>>> {
    let path = path_of(array(&answer["points"])?, array(&answer["ends"])?);
    Ok(path.iter().map(|c| c.iter().map(|p| p.iter().map(|&x| x as f64).collect()).collect()).collect())
}

fn image(size: [f64; 2], place: Option<[f64; 3]>, pixels: &[String]) -> Vec<String> {
    let place =
        place.map_or("no place".to_string(), |p| format!("at {}, and {} on", list(&p[..2]), shown(p[2])));
    let rows = pixels.chunks((size[0] as usize).max(1)).map(|row| row.join(" "));
    [format!("{} by {}", shown(size[0]), shown(size[1])), place].into_iter().chain(rows).collect()
}

fn texts(value: &Value) -> Result<Vec<String>> {
    Ok(array(value)?.iter().map(Value::to_string).collect())
}

fn numbers<const N: usize>(value: &Value) -> Result<[f64; N]> {
    let all = array(value)?.iter().map(number).collect::<Result<Vec<_>>>()?;
    all.try_into().map_err(|_| anyhow::anyhow!("not {N} numbers: {value}"))
}

/// Where a picture of some size is.
fn picture([wide, high]: [f64; 2], place: [f64; 2]) -> Vec<String> {
    vec![format!("{} by {} at {}", shown(wide), shown(high), list(&place))]
}

/// How large a PNG in hexadecimal digits is.
fn size_of(png: &Value) -> Result<[f64; 2]> {
    let digits = png.as_str().context("no data")?;
    let number = |at: usize| -> Result<f64> {
        let own = digits.get(2 * at..2 * at + 8).context("a PNG without a header")?;
        Ok(f64::from(u32::from_str_radix(own, 16)?))
    };
    Ok([number(16)?, number(20)?])
}

/// What is painted, a line for each thing, two spaces further in for what is inside of it.
fn paints(ops: &[Op], depth: usize, out: &mut Vec<String>) {
    for op in ops {
        let (head, inner) = match op {
            Op::Glyph(glyph, _, all) => (format!("inside of glyph {glyph}"), &all[..]),
            Op::Box(corners, _, all) => (format!("inside of {}", list(corners)), &all[..]),
            Op::Group(mode, all) => (format!("together, with mode {mode}"), &all[..]),
            Op::Fill(kind, numbers, extend, stops, _) => {
                // an entry that the palette has not is below 0, with its number
                let named = |color: &[f64; 4]| match color[0] < 0.0 {
                    true => format!("entry {}", shown(color[1])),
                    false => list(color),
                };
                let colors = stops.iter().map(|(at, color)| match *kind {
                    "solid" => named(color),
                    _ => format!("{} at {}", named(color), shown(*at)),
                });
                let colors = colors.collect::<Vec<_>>().join(", ");
                let how = if *kind == "solid" {
                    String::new()
                } else {
                    format!("{}, extend {extend}, ", list(numbers))
                };
                (format!("{kind} {how}{colors}"), &[][..])
            }
        };
        out.push(format!("{}{head}", "| ".repeat(depth)));
        paints(inner, depth + 1, out);
    }
}

fn painted(ops: &[Op], is_skrifa: bool) -> Vec<String> {
    let mut out = Vec::new();
    paints(&colors::all_moved(ops, is_skrifa), 0, &mut out);
    if out.is_empty() { vec!["a glyph that is clear".to_string()] } else { out }
}

/// From the lowest of some places to the highest one.
fn edges(mut all: Vec<f64>) -> Vec<String> {
    all.sort_by(f64::total_cmp);
    let ends = all.first().zip(all.last());
    vec![
        ends.map_or("no edge".to_string(), |(low, high)| format!("from {} to {}", shown(*low), shown(*high))),
    ]
}

/// The glyphs of a text, a line for each.
fn line(answer: &shaping::Answer) -> Vec<String> {
    let of = |(a, b): shaping::Fraction| a as f64 / b as f64;
    let one = |(glyph, _, character, x, y, on): &shaping::Placed| {
        format!(
            "glyph {glyph} of character {character} at {}, and {} on",
            list(&[of(*x), of(*y)]),
            shown(of(*on))
        )
    };
    if answer.glyphs.is_empty() {
        vec!["no glyph".to_string()]
    } else {
        answer.glyphs.iter().map(one).collect()
    }
}

/// What our program has given, in lines.
fn ours(asked: &Asked, answer: &Value) -> Result<Vec<String>> {
    let nothing = || vec![NOTHING.to_string()];
    if !answer["fault"].is_null() {
        return Ok(nothing());
    }
    let own = |name: &str| {
        let own = &answer[name];
        (!own.is_null() && own.get("fault").is_none()).then(|| own.clone())
    };
    Ok(match asked.asks {
        Kind::Outline => {
            let own = &answer["glyphs"][0];
            let lines = match own["fault"].is_null() {
                true => {
                    let advance =
                        if own["advance"].is_null() { None } else { Some(number(&own["advance"])?) };
                    glyph(advance, &crate::outlines::of_ours(own)?.points.path())
                }
                false => nothing(),
            };
            at(&answer["place"], lines)
        }
        Kind::Fit => {
            let own = &answer["glyphs"][asked.glyph - asked.first()];
            if own.is_null() || !own["fault"].is_null() {
                return Ok(nothing());
            }
            glyph(Some(number(&own["advance"][0])?), &walked(own)?)
        }
        Kind::Bitmap => match own(if asked.color { "colors" } else { "bitmap" }) {
            None => nothing(),
            Some(own) => {
                let place = match (own["bearing"].is_null(), own["advance"].as_f64()) {
                    (false, Some(advance)) => {
                        let [x, y] = numbers(&own["bearing"])?;
                        Some([x, y, advance])
                    }
                    _ => None,
                };
                image(numbers(&own["size"])?, place, &texts(&own["pixels"])?)
            }
        },
        Kind::Lines => {
            let [above, below, gap, _] = numbers(&answer["lines"])?;
            vec![list(&[above, below, gap])]
        }
        Kind::Picture => match own(if asked.color { "colors" } else { "picture" }) {
            None => nothing(),
            Some(own) => {
                let form = own["form"].as_str().unwrap_or(PNG);
                if form != PNG {
                    return Ok(vec![format!("a picture of the form {form}")]);
                }
                let data = &own[if asked.color { "png" } else { "data" }];
                let place = if asked.color {
                    let ([x, top], [_, height], [across, up]) =
                        (numbers(&own["bearing"])?, numbers(&own["size"])?, numbers(&own["ppem"])?);
                    [x * EM / across, (top - height) * EM / up]
                } else {
                    numbers(&own["place"])?
                };
                picture(size_of(data)?, place)
            }
        },
        Kind::Paint => match own("painted") {
            None => nothing(),
            Some(own) => painted(&colors::tree(&own)?, false),
        },
        Kind::Colors => match own("painted") {
            None => nothing(),
            Some(own) => vec![list(&numbers::<4>(&own["colors"][0])?)],
        },
        Kind::Stems => match own("stems") {
            None => nothing(),
            Some(own) => {
                let lying = array(&own)?.iter().filter(|stem| stem["direction"] == "lies");
                let all = lying.flat_map(|stem| [&stem["low"], &stem["high"]]).filter(|edge| !edge.is_null());
                edges(all.map(|edge| number(&edge[1])).collect::<Result<_>>()?)
            }
        },
        Kind::Heights => match own("mathematics") {
            None => nothing(),
            Some(own) => vec![list(&[number(&own["constants"][2])?, number(&own["constants"][3])?])],
        },
        Kind::Text => line(&shaping::Answer::deserialize(answer).context("no answer about a text")?),
        Kind::Gasp => match own("wanted") {
            None => nothing(),
            Some(own) => {
                let flags = array(&own)?.iter().zip([1, 2, 4, 8]);
                vec![flags.map(|(is, bit)| if is == true { bit } else { 0 }).sum::<u32>().to_string()]
            }
        },
    })
}

/// What a library has given, in the same lines.
fn theirs(asked: &Asked, who: Who, answer: &Value) -> Result<Vec<String>> {
    let nothing = vec![NOTHING.to_string()];
    Ok(match asked.asks {
        Kind::Outline => {
            let own = &answer["glyphs"][0];
            let lines = if own.is_null() {
                nothing
            } else {
                let path = if who == Who::FreeType { of_freetype(own)?.path() } else { of_path(own)? };
                glyph(own["advance"].as_f64(), &path)
            };
            at(&answer["place"], lines)
        }
        Kind::Fit => {
            let own = &answer["glyphs"][asked.glyph - asked.first()];
            if own.is_null() {
                nothing
            } else if who == Who::Skrifa {
                let path = of_path(own)?;
                let path: Vec<Vec<Vec<f64>>> = path
                    .iter()
                    .map(|c| c.iter().map(|p| p.iter().map(|x| x * 64.0).collect()).collect())
                    .collect();
                glyph(own["advance"].as_f64().map(|x| x * 64.0), &path)
            } else {
                glyph(own["advance"].as_f64(), &walked(own)?)
            }
        }
        Kind::Bitmap => {
            let own = &answer[asked.glyph];
            if own.is_null() {
                nothing
            } else {
                let place = if who == Who::Skrifa {
                    "place"
                } else if asked.down {
                    "down"
                } else {
                    "across"
                };
                image(numbers(&own["size"])?, Some(numbers(&own[place])?), &texts(&own["pixels"])?)
            }
        }
        Kind::Picture if who != Who::Skrifa && answer.is_null() => nothing,
        Kind::Picture if who == Who::HarfBuzz => {
            let [wide, high, x, y, _, height] = numbers(answer)?;
            picture([wide, high], [x, y + height])
        }
        Kind::Picture if who == Who::FreeType => {
            let (units, [x, y]) = (EM / number(&answer["strike"])?, numbers(&answer["place"])?);
            let mut lines = picture(numbers(&answer["size"])?, [x * units, y * units]);
            if answer["first"] != 0 {
                lines.push("turned around".to_string());
            }
            lines
        }
        Kind::Picture => {
            let own = &answer[asked.glyph];
            if own.is_null() {
                nothing
            } else {
                // pixels of the strike, from a corner in units of the font
                let ([x, y, _], [left, low]) = (numbers(&own["place"])?, numbers(&own["corner"])?);
                let units = EM / number(&own["strike"])?;
                // that of `CBDT` is said by its upper edge
                let below = if asked.color { number(&own["size"][1])? } else { 0.0 };
                let place = [left + x * units, low + (y - below) * units];
                picture(numbers(&own["size"])?, place)
            }
        }
        Kind::Paint if answer.is_null() => nothing,
        Kind::Paint => {
            let (said, all): (Vec<&Value>, Vec<&Value>) =
                array(answer)?.iter().partition(|op| op[0] == "error" || op[0] == "stop");
            if said.iter().any(|op| op[0] == "error") {
                return Ok(vec!["an error".to_string()]);
            }
            let mut lines = painted(&colors::of_engine(&json!(all))?, who == Who::Skrifa);
            lines.extend(said.iter().map(|_| "and nothing more".to_string()));
            lines
        }
        Kind::Colors if answer.is_null() => nothing,
        Kind::Colors => vec![list(&numbers::<4>(answer)?)],
        Kind::Stems => {
            let (own, units) = (&answer["glyphs"][0], EM / asked.size as f64);
            if own.is_null() {
                nothing
            } else if who == Who::Skrifa {
                let path = of_path(own)?;
                let all = path.iter().flatten().filter_map(|points| points.last());
                edges(all.map(|y| y * units).collect())
            } else {
                let points = array(&own["points"])?.iter();
                edges(points.map(|p| Ok(number(&p[1])? / 64.0 * units)).collect::<Result<_>>()?)
            }
        }
        Kind::Heights => match answer.is_null() {
            true => nothing,
            false => vec![list(&[number(&answer["constants"][2])?, number(&answer["constants"][3])?])],
        },
        Kind::Text if answer.is_null() => nothing,
        Kind::Text => line(&shaping::theirs(answer, None)?),
        Kind::Lines if answer.is_null() => nothing,
        Kind::Lines => vec![list(&numbers::<3>(answer)?)],
        Kind::Gasp => match answer.as_i64() {
            None | Some(-1) => nothing,
            Some(flags) => vec![flags.to_string()],
        },
    })
}

/// The cases of a text by their names, from the root of the checkout on.
fn given(root: &Path) -> Result<Vec<(String, PathBuf, Given)>> {
    let mut all = Vec::new();
    for text in TEXTS {
        let folder = root.join(PROFILES).join(text);
        let found = std::fs::read_dir(&folder).with_context(|| format!("reading {}", folder.display()))?;
        for entry in found {
            let path = entry?.path();
            if path.extension().is_none_or(|end| end != GIVEN) {
                continue;
            }
            let name = format!("{text}/{}", path.file_stem().unwrap_or_default().to_string_lossy());
            let own = Given::read(&std::fs::read_to_string(&path)?).with_context(|| name.clone())?;
            all.push((name, path, own));
        }
    }
    all.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(all)
}

/// The suite: each case once for everybody whose lines it has.
pub struct Rows;

impl Suite for Rows {
    fn name(&self) -> &str {
        "rows"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let mut all = Vec::new();
        for (name, _, given) in given(&inputs.own().join("../../.."))? {
            let asked: Asked = serde_json::from_str(&given.input).with_context(|| name.clone())?;
            for (who, gives) in &given.gives {
                let asks = Who::of(who).with_context(|| name.clone())?;
                all.push(Case {
                    id: format!("{}/{name}/{who}", asks.slice()),
                    request: asked.request(asks),
                    expected: json!({ "asked": asked, "gives": gives, "notYet": given.not_yet.contains(who) }),
                });
            }
        }
        Ok(all)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        let read = Asked::deserialize(&case.expected["asked"]).context("no case");
        match read.and_then(|asked| ours(&asked, answer)) {
            Ok(lines) => match (json!(lines) == case.expected["gives"], case.expected["notYet"] == true) {
                (true, false) | (false, true) => Verdict::pass(),
                (true, true) => Verdict::fail("it does so already, and the case says `not yet`"),
                (false, false) => Verdict::fail(format!("it gives {}", lines.join(" / "))),
            },
            Err(why) => Verdict::fail(format!("{why:#}")),
        }
    }
}

/// The lines that somebody gives, and those that our program gives for it.
type Gives = (Vec<String>, Vec<String>);

/// Our program and the three libraries.
struct Sides {
    ours: Worker,
    freetype: Worker,
    harfbuzz: Worker,
    skrifa: Worker,
}

impl Sides {
    fn of(options: &Options) -> Result<Sides> {
        Ok(Sides {
            ours: options.ours(),
            freetype: worker(freetype(options.input("freetype")?)?),
            harfbuzz: worker(harfbuzz(options.input("harfbuzz")?)?),
            skrifa: worker(skrifa(options.input("skrifa")?)?),
        })
    }

    /// What everybody gives who has an answer, each with what our program gives for it.
    fn ask(&mut self, asked: &Asked, found: &Path) -> Result<BTreeMap<String, Gives>> {
        let digits = asked.digits();
        let bytes =
            digits.as_bytes().chunks(2).map(|two| Ok(u8::from_str_radix(std::str::from_utf8(two)?, 16)?));
        let path = found.join("row.ttf");
        std::fs::write(&path, bytes.collect::<Result<Vec<u8>>>()?)?;
        let file = path.to_str().context("a path is not UTF-8")?;
        let mut all = BTreeMap::new();
        for (name, who) in ALL.into_iter().filter(|(_, who)| who.answers(asked)) {
            let mine: Value = answer(self.ours.ask(&asked.request(who))?)?;
            let mine = ours(asked, &mine)?;
            let other = match who {
                Who::Standard => mine.clone(),
                Who::FreeType | Who::FreeType35 => {
                    theirs(asked, who, &answer(self.freetype.ask(&asked.line(who, file))?)?)?
                }
                Who::HarfBuzz => theirs(asked, who, &answer(self.harfbuzz.ask(&asked.line(who, file))?)?)?,
                Who::Skrifa => theirs(asked, who, &answer(self.skrifa.ask(&asked.line(who, file))?)?)?,
            };
            all.insert(name.to_string(), (other, mine));
        }
        Ok(all)
    }
}

/// Every case in the libraries. With `LEAN_WEB_WRITE_ROWS` what they give goes into the files, and somebody reads what has changed. What the text gives is there before, and no program writes it (`Given::with_answers`).
fn run(options: &Options) -> Result<bool> {
    let mut sides = Sides::of(options)?;
    std::fs::create_dir_all(&options.found)?;
    let writes = std::env::var_os("LEAN_WEB_WRITE_ROWS").is_some();
    let (mut count, mut wrong) = (0, 0);
    for (name, path, given) in given(Path::new("."))? {
        let asked: Asked = serde_json::from_str(&given.input).with_context(|| name.clone())?;
        let all = sides.ask(&asked, &options.found).with_context(|| name.clone())?;
        count += all.len();
        if writes {
            let ours = all.iter().map(|(who, (_, mine))| (who.clone(), mine.clone())).collect();
            let theirs = all.into_iter().filter(|(who, _)| who != STANDARD);
            let theirs = theirs.map(|(who, (other, _))| (who, other)).collect();
            let given = given.with_answers(theirs, &ours).with_context(|| name.clone())?;
            std::fs::write(&path, given.write())?;
            continue;
        }
        for (who, (other, _)) in &all {
            // What our program does not do yet of what the text asks for, the suite knows.
            let is_not_yet = who == STANDARD && given.not_yet.contains(who);
            if given.gives.get(who) != Some(other) && !is_not_yet {
                wrong += 1;
                println!("{name}: {who} gives {}", other.join(" / "));
            }
        }
        if let Some(who) = given.gives.keys().find(|who| !all.contains_key(*who)) {
            bail!("{name}: nobody asks {who} that");
        }
    }
    ensure!(count > 0, "no case");
    println!("{count} answers, {wrong} other than the cases say");
    Ok(wrong == 0)
}

pub fn main(arguments: &[String]) -> ExitCode {
    match Options::of(arguments).and_then(|options| run(&options)) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(why) => {
            eprintln!("fonts-check compare rows: {why:#}");
            ExitCode::from(2)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn asked(kind: Kind) -> Asked {
        Asked {
            asks: kind,
            glyph: 0,
            axes: vec![],
            size: 10,
            up: None,
            from: None,
            down: false,
            color: false,
            draws: Draws::Black,
            at: [0, 0],
            text: vec![],
            how: Map::new(),
            zeros: 0,
            font: String::new(),
        }
    }

    /// spec 064 FR22; spec 004 FR6, FR20: two answers are the same when every line is, and each number that is another one makes another line.
    #[test]
    fn wrong_rows_are_refused() {
        let outline = asked(Kind::Outline);
        let right = json!({ "place": [5], "glyphs": [{ "advance": 500.0, "path": [[[0, 0], [10, 0], [0, 20], [0, 0]]] }] });
        let lines = theirs(&outline, Who::Skrifa, &right).unwrap();
        assert_eq!(lines, ["at 5", "advance 500", "0 0, 10 0, 0 20"]);
        let points = json!({ "place": [5], "glyphs": [{ "advance": 500.0, "points": [[0, 0, 1], [640, 0, 1], [0, 1280, 1]], "ends": [2] }] });
        assert_eq!(theirs(&outline, Who::FreeType, &points).unwrap(), lines);
        for (from, to) in [("[5]", "[6]"), ("500.0", "501.0"), ("[10,0]", "[11,0]")] {
            let other = serde_json::from_str(&right.to_string().replacen(from, to, 1)).unwrap();
            assert_ne!(theirs(&outline, Who::Skrifa, &other).unwrap(), lines, "{from}");
        }
        let none = json!({ "place": [], "glyphs": [null] });
        assert_eq!(theirs(&outline, Who::HarfBuzz, &none).unwrap(), [NOTHING]);
        let wanted = json!({ "wanted": [true, true, false, true] });
        assert_eq!(ours(&asked(Kind::Gasp), &wanted).unwrap(), ["11"]);
        assert_eq!(theirs(&asked(Kind::Gasp), Who::FreeType, &json!(-1)).unwrap(), [NOTHING]);
        // a text in both forms: HarfBuzz says how far each glyph is from the pen, and our program where it is on the line
        let text = asked(Kind::Text);
        let own = json!({ "direction": "ltr", "unitsPerEm": 1000, "glyphs": [[7, "", 0, [0, 1], [0, 1], [500, 1]], [8, "", 1, [490, 1], [20, 1], [0, 1]]] });
        let other = json!({ "direction": "ltr", "unitsPerEm": 1000, "glyphs": [[7, "a", 0, 0, 0, 500, 0], [8, "gid8", 1, -10, 20, 0, 0]] });
        let lines = ours(&text, &own).unwrap();
        assert_eq!(
            lines,
            ["glyph 7 of character 0 at 0 0, and 500 on", "glyph 8 of character 1 at 490 20, and 0 on"]
        );
        assert_eq!(theirs(&text, Who::HarfBuzz, &other).unwrap(), lines);
        for (from, to) in [
            ("8,\"gid8\",1", "9,\"gid8\",1"),
            ("8,\"gid8\",1", "8,\"gid8\",0"),
            ("-10", "-11"),
            ("20", "21"),
            ("500", "501"),
        ] {
            let wrong = serde_json::from_str(&other.to_string().replacen(from, to, 1)).unwrap();
            assert_ne!(theirs(&text, Who::HarfBuzz, &wrong).unwrap(), lines, "{from}");
        }
        assert_eq!(
            ours(&text, &json!({ "direction": "ltr", "unitsPerEm": 1, "glyphs": [] })).unwrap(),
            ["no glyph"]
        );
    }

    /// spec 064 FR22; spec 002 FR12: the lines that our own program wrote are no answers of anybody else, and count in a slice of their own.
    #[test]
    fn lines_of_our_own_count_apart() {
        let ours: Vec<&str> =
            ALL.iter().filter(|(_, who)| who.slice() == "written-by-us").map(|(name, _)| *name).collect();
        assert_eq!(ours, ["standard"]);
        assert!(ALL.iter().all(|(name, who)| *name == "standard" || who.slice() == "libraries"));
    }

    /// spec 064 FR22; spec 004 FR20: a case that says `not yet` fails when our program does so already, and any other one when it does not.
    #[test]
    fn rows_that_are_not_yet() {
        let judged = |gives: &str, not_yet: bool| {
            let expected = json!({ "asked": asked(Kind::Gasp), "gives": [gives], "notYet": not_yet });
            let case = Case { id: "a".into(), request: Value::Null, expected };
            Rows.judge(&case, &json!({ "wanted": [true, false, false, false] })) == Verdict::pass()
        };
        assert!(judged("1", false) && judged("3", true) && !judged("1", true) && !judged("3", false));
    }
}
