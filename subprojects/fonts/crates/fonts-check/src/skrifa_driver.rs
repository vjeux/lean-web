#![forbid(unsafe_code)]
//! What skrifa makes of the embedded bitmaps and of the color glyphs of a font (spec 064 FR21, FR5), for `fonts-check compare bitmaps` and `compare colors`: Chromium takes both with this
//! library, through Skia. `engines.rs` compiles it with the pinned crates. Each line that it reads is a string of JSON:
//!
//! `"<path>|<pixels per em>|<glyphs>|<1 for colors>"`: a line with a value for each glyph from 0 on: null where skrifa has no bitmap, or the size of the strike that it takes, the size of the
//! image, where it is for text across, and its pixels from the top as they are stored: of one bit, of 2, 4 or 8, or red, green, blue and alpha in one number; a file in PNG is its length below 0. A picture
//! of `sbix` has its place in pixels from a corner, whose place is beside it in units of the font.
//!
//! `"outlines|<path>|<the first glyph>|<how many>|<places on the axes in 65536ths, with commas>|<the normalized place in 1/16384>"`: the normalized place that skrifa has, and at the one that was
//! given for each glyph its advance and its path in units of the font: for
//! each contour its first point and the points of each line and curve. Null for a glyph that it doesn't draw. Without a normalized place it has its own.
//!
//! `"lines|<path>|<places>"`: its ascender, its descender and the gap between two lines, in units of the font.
//!
//! `"hinted|<path>|<the first glyph>|<how many>|<64ths of a pixel for an em>|<mode>|<the normalized place in 1/16384>"`: the same in pixels for glyphs that their instructions have fitted to the grid.
//!
//! `"paint|<path>|<glyph>|<places on the axes in 1/16384, with commas>"`: what it paints, in the form of `harfbuzz_driver.cc`, but for gradients, whose stops go from 0 to 1 here: a linear one is between
//! two points, and a sweep has its angles in degrees with the clock. It is null for a glyph without colors, and the last one is an error if there was one.

use std::io::{BufRead as _, Write as _};

use skrifa::bitmap::{BitmapData, BitmapGlyph};
use skrifa::color::{Brush, ColorPainter, ColorStop, CompositeMode, Extend, Transform};
use skrifa::instance::{Location, LocationRef, NormalizedCoord};
use skrifa::outline::{DrawSettings, Engine, HintingInstance, HintingOptions, OutlinePen, SmoothMode, Target};
use skrifa::metrics::BoundingBox;
use skrifa::prelude::{GlyphId, Size};
use skrifa::raw::TableProvider as _;
use skrifa::{FontRef, MetadataProvider as _};

/// What is painted, one behind the other, with the transform that each is under.
struct Paints {
    /// Red, green, blue and alpha of the first palette.
    palette: Vec<[u8; 4]>,
    transforms: Vec<Transform>,
    all: Vec<String>,
}

/// Numbers as they are: what 32 bits have has more digits than it takes to tell it from the next one.
fn list(numbers: &[f32]) -> String {
    let all: Vec<String> = numbers.iter().map(|n| format!("{:?}", f64::from(*n))).collect();
    format!("[{}]", all.join(","))
}

impl Paints {
    fn add(&mut self, kind: &str, rest: &str) {
        let t = self.transforms.last().expect("the first one is never taken away");
        let place = list(&[t.xx, t.yx, t.xy, t.yy, t.dx, t.dy]);
        self.all.push(format!("[\"{kind}\",{place}{rest}]"));
    }

    fn color(&self, index: u16, alpha: f32) -> String {
        let own = if index == 0xFFFF { Some([0, 0, 0, 255]) } else { self.palette.get(usize::from(index)).copied() };
        // whoever draws decides what an entry is that the palette has not: it has -1 and its number
        let Some([red, green, blue, own]) = own else { return list(&[0.0, -1.0, index.into(), 0.0, 0.0]) };
        let is_text = if index == 0xFFFF { 1.0 } else { 0.0 };
        list(&[is_text, red.into(), green.into(), blue.into(), f32::from(own) * alpha.clamp(0.0, 1.0)])
    }

    fn line(&self, extend: Extend, stops: &[ColorStop]) -> String {
        let all: Vec<String> = stops
            .iter()
            .map(|stop| format!("[{},{}]", list(&[stop.offset]), self.color(stop.palette_index, stop.alpha)))
            .collect();
        let extend = match extend {
            Extend::Repeat => 1,
            Extend::Reflect => 2,
            _ => 0,
        };
        format!(",{extend},[{}]", all.join(","))
    }
}

impl ColorPainter for Paints {
    fn push_transform(&mut self, t: Transform) {
        let own = *self.transforms.last().expect("the first one is never taken away");
        self.transforms.push(own * t);
    }

    fn pop_transform(&mut self) {
        self.transforms.pop();
    }

    fn push_clip_glyph(&mut self, glyph: GlyphId) {
        self.add("glyph", &format!(",{}", glyph.to_u32()));
    }

    fn push_clip_box(&mut self, b: BoundingBox) {
        self.add("box", &format!(",{}", list(&[b.x_min, b.y_min, b.x_max, b.y_max])));
    }

    fn pop_clip(&mut self) {
        self.add("end", "");
    }

    fn fill(&mut self, brush: Brush<'_>) {
        match brush {
            Brush::Solid { palette_index, alpha } => {
                let color = self.color(palette_index, alpha);
                self.add("solid", &format!(",{color}"));
            }
            Brush::LinearGradient { p0, p1, color_stops, extend } => {
                let line = self.line(extend, color_stops);
                self.add("linear", &format!(",{}{line}", list(&[p0.x, p0.y, p1.x, p1.y])));
            }
            Brush::RadialGradient { c0, r0, c1, r1, color_stops, extend } => {
                let line = self.line(extend, color_stops);
                self.add("radial", &format!(",{}{line}", list(&[c0.x, c0.y, r0, c1.x, c1.y, r1])));
            }
            Brush::SweepGradient { c0, start_angle, end_angle, color_stops, extend } => {
                let line = self.line(extend, color_stops);
                self.add("sweep", &format!(",{}{line}", list(&[c0.x, c0.y, start_angle, end_angle])));
            }
        }
    }

    fn push_layer(&mut self, _: CompositeMode) {
        self.add("group", "");
    }

    fn pop_layer_with_mode(&mut self, mode: CompositeMode) {
        self.add("mode", &format!(",{}", mode as u8));
    }
}

/// The contours of a path, as far as they have come.
#[derive(Default)]
struct Contours(Vec<String>);

impl Contours {
    fn add(&mut self, numbers: &[f32]) {
        let now = self.0.last_mut().expect("a path begins with a place");
        now.push(',');
        now.push_str(&list(numbers));
    }
}

impl OutlinePen for Contours {
    fn move_to(&mut self, x: f32, y: f32) {
        self.0.push(list(&[x, y]));
    }

    fn line_to(&mut self, x: f32, y: f32) {
        self.add(&[x, y]);
    }

    fn quad_to(&mut self, cx0: f32, cy0: f32, x: f32, y: f32) {
        self.add(&[cx0, cy0, x, y]);
    }

    fn curve_to(&mut self, cx0: f32, cy0: f32, cx1: f32, cy1: f32, x: f32, y: f32) {
        self.add(&[cx0, cy0, cx1, cy1, x, y]);
    }

    fn close(&mut self) {}
}

/// The place that values of its axes have in a font, in 65536ths.
fn location_of(font: &FontRef<'_>, places: &str) -> Location {
    let values = places.split(',').filter(|place| !place.is_empty()).map(|place| place.parse::<f32>().expect("a place") / 65536.0);
    font.axes().location(font.axes().iter().map(|axis| axis.tag()).zip(values))
}

fn lines(path: &str, places: &str) -> String {
    let data = std::fs::read(path).expect("the font");
    let Ok(font) = FontRef::new(&data) else { return "null".to_string() };
    let own = font.metrics(Size::unscaled(), &location_of(&font, places));
    list(&[own.ascent, own.descent, own.leading])
}

fn outlines(path: &str, first: u32, count: u32, places: &str, normalized: &str) -> String {
    let data = std::fs::read(path).expect("the font");
    let Ok(font) = FontRef::new(&data) else { return format!("{{\"place\":[],\"glyphs\":[{}]}}", vec!["null"; count as usize].join(",")) };
    let own = location_of(&font, places);
    let normalized: Vec<NormalizedCoord> = normalized
        .split(',')
        .filter(|place| !place.is_empty())
        .map(|place| NormalizedCoord::from_bits(place.parse().expect("a place")))
        .collect();
    let location = if normalized.is_empty() { LocationRef::from(&own) } else { LocationRef::new(&normalized) };
    // as many pixels per em as the font has units: without a size all numbers are whole
    let size = Size::new(font.head().map_or(1000.0, |head| f32::from(head.units_per_em())));
    let (all, metrics) = (font.outline_glyphs(), font.glyph_metrics(size, location));
    let one = |glyph: u32| {
        let mut contours = Contours::default();
        let drawn = all.get(GlyphId::new(glyph))?.draw(DrawSettings::unhinted(size, location), &mut contours);
        drawn.ok()?;
        let contours: Vec<String> = contours.0.iter().map(|contour| format!("[{contour}]")).collect();
        let advance = metrics.advance_width(GlyphId::new(glyph)).map_or("null".to_string(), |a| format!("{a:?}"));
        Some(format!("{{\"advance\":{advance},\"path\":[{}]}}", contours.join(",")))
    };
    let glyphs: Vec<String> = (first..first + count).map(|glyph| one(glyph).unwrap_or_else(|| "null".to_string())).collect();
    let place: Vec<String> = own.coords().iter().map(|place| place.to_bits().to_string()).collect();
    format!("{{\"place\":[{}],\"glyphs\":[{}]}}", place.join(","), glyphs.join(","))
}

/// Glyphs that their instructions have fitted to the grid, for the way of drawing that `how` names: `mono`, or a mode with `+symmetric` and `+linear` behind it.
fn hinted(path: &str, first: u32, count: u32, size: f32, how: &str, normalized: &str) -> String {
    let data = std::fs::read(path).expect("the font");
    let none = || format!("{{\"glyphs\":[{}]}}", vec!["null"; count as usize].join(","));
    let Ok(font) = FontRef::new(&data) else { return none() };
    let normalized: Vec<NormalizedCoord> = normalized
        .split(',')
        .filter(|place| !place.is_empty())
        .map(|place| NormalizedCoord::from_bits(place.parse().expect("a place")))
        .collect();
    let all = font.outline_glyphs();
    let mode = match how.split('+').next().expect("a mode") {
        "mono" => None,
        "normal" => Some(SmoothMode::Normal),
        "light" => Some(SmoothMode::Light),
        "lcd" => Some(SmoothMode::Lcd),
        "vertical" => Some(SmoothMode::VerticalLcd),
        other => panic!("no mode {other}"),
    };
    let target = mode.map_or(Target::Mono, |mode| Target::Smooth {
        mode,
        symmetric_rendering: how.contains("+symmetric"),
        preserve_linear_metrics: how.contains("+linear"),
    });
    let options = HintingOptions { engine: Engine::Interpreter, target };
    let Ok(instance) = HintingInstance::new(&all, Size::new(size), LocationRef::new(&normalized), options) else { return none() };
    let one = |glyph: u32| {
        let mut contours = Contours::default();
        let metrics = all.get(GlyphId::new(glyph))?.draw(DrawSettings::hinted(&instance, false), &mut contours).ok()?;
        let contours: Vec<String> = contours.0.iter().map(|contour| format!("[{contour}]")).collect();
        Some(format!("{{\"advance\":{},\"path\":[{}]}}", metrics.advance_width.map_or("null".to_string(), |a| format!("{a:?}")), contours.join(",")))
    };
    let glyphs: Vec<String> = (first..first + count).map(|glyph| one(glyph).unwrap_or_else(|| "null".to_string())).collect();
    format!("{{\"glyphs\":[{}]}}", glyphs.join(","))
}

fn paints(path: &str, glyph: u32, places: &str) -> String {
    let data = std::fs::read(path).expect("the font");
    let Ok(font) = FontRef::new(&data) else { return "null".to_string() };
    let Some(glyph) = font.color_glyphs().get(GlyphId::new(glyph)) else { return "null".to_string() };
    let places: Vec<NormalizedCoord> = places
        .split(',')
        .filter(|place| !place.is_empty())
        .map(|place| NormalizedCoord::from_bits(place.parse().expect("a place")))
        .collect();
    let palette = font
        .cpal()
        .ok()
        .and_then(|cpal| {
            let first = usize::from(cpal.color_record_indices().first()?.get());
            let records = cpal.color_records_array()?.ok()?;
            let own = records.get(first..first + usize::from(cpal.num_palette_entries()))?;
            Some(own.iter().map(|c| [c.red(), c.green(), c.blue(), c.alpha()]).collect())
        })
        .unwrap_or_default();
    let mut all = Paints { palette, transforms: vec![Transform::default()], all: Vec::new() };
    if let Err(why) = glyph.paint(LocationRef::new(&places), &mut all) {
        all.all.push(format!("[\"error\",{:?}]", why.to_string()));
    }
    format!("[{}]", all.all.join(","))
}

/// The pixels of an image, as numbers.
fn pixels(glyph: &BitmapGlyph) -> String {
    let (width, height) = (glyph.width as usize, glyph.height as usize);
    let all: Vec<String> = match &glyph.data {
        BitmapData::Bgra(data) => {
            data.chunks(4).map(|c| u32::from_be_bytes([c[2], c[1], c[0], c[3]]).to_string()).collect()
        }
        BitmapData::Png(data) => vec![format!("-{}", data.len())],
        BitmapData::Mask(mask) => {
            let bits = mask.bpp as usize;
            // a row of bytes, or all rows one behind the other
            let row = if mask.is_packed { width * bits } else { (width * bits).div_ceil(8) * 8 };
            let mut all = Vec::new();
            for y in 0..height {
                for x in 0..width {
                    let at = y * row + x * bits;
                    let two = u16::from(*mask.data.get(at / 8).unwrap_or(&0)) << 8
                        | u16::from(*mask.data.get(at / 8 + 1).unwrap_or(&0));
                    all.push(((two >> (16 - bits - at % 8)) & ((1 << bits) - 1)).to_string());
                }
            }
            all
        }
    };
    all.join(",")
}

fn main() {
    let input = std::io::stdin();
    let mut output = std::io::BufWriter::new(std::io::stdout().lock());
    for line in input.lock().lines() {
        let line = line.expect("a line");
        let asked = line.trim().trim_matches('"');
        let parts: Vec<&str> = asked.split('|').collect();
        let asked = match parts[..] {
            ["paint", path, glyph, places] => Some(paints(path, glyph.parse().expect("a glyph"), places)),
            ["lines", path, places] => Some(lines(path, places)),
            ["hinted", path, first, count, size, how, normalized] => Some(hinted(
                path,
                first.parse().expect("a glyph"),
                count.parse().expect("a count"),
                size.parse::<f32>().expect("a size") / 64.0,
                how,
                normalized,
            )),
            ["outlines", path, first, count, places, normalized] => {
                Some(outlines(path, first.parse().expect("a glyph"), count.parse().expect("a count"), places, normalized))
            }
            _ => None,
        };
        if let Some(answer) = asked {
            writeln!(output, "{answer}").expect("writing");
            output.flush().expect("writing");
            continue;
        }
        let [path, size, count, _] = parts[..] else { panic!("no request: {line}") };
        let (size, count): (f32, u32) = (size.parse().expect("a size"), count.parse().expect("a count"));
        let data = std::fs::read(path).expect("the font");
        let answers: Vec<String> = match FontRef::new(&data) {
            Err(_) => (0..count).map(|_| "null".to_string()).collect(),
            Ok(font) => {
                let strikes = font.bitmap_strikes();
                (0..count)
                    .map(|glyph| match strikes.glyph_for_size(Size::new(size), GlyphId::new(glyph)) {
                        None => "null".to_string(),
                        Some(g) => format!(
                            "{{\"strike\":{},\"corner\":[{},{}],\"size\":[{},{}],\"place\":[{},{},{}],\"pixels\":[{}]}}",
                            g.ppem_y,
                            g.bearing_x,
                            g.bearing_y,
                            g.width,
                            g.height,
                            g.inner_bearing_x,
                            g.inner_bearing_y,
                            g.advance.map_or(-1.0, |a| a),
                            pixels(&g)
                        ),
                    })
                    .collect()
            }
        };
        writeln!(output, "[{}]", answers.join(",")).expect("writing");
        output.flush().expect("writing");
    }
}
