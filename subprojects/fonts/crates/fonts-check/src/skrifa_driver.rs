#![forbid(unsafe_code)]
//! What skrifa makes of the embedded bitmaps and of the color glyphs of a font (spec 064 FR21, FR5), for `fonts-check compare bitmaps` and `compare colors`: Chromium takes both with this
//! library, through Skia. `engines.rs` compiles it with the pinned crates. Each line that it reads is a string of JSON:
//!
//! `"<path>|<pixels per em>|<glyphs>|<1 for colors>"`: a line with a value for each glyph from 0 on: null where skrifa has no bitmap, or the size of the strike that it takes, the size of the
//! image, where it is for text across, and its pixels from the top as they are stored: of one bit, of 2, 4 or 8, or red, green, blue and alpha in one number; a file in PNG is its length.
//!
//! `"paint|<path>|<glyph>|<places on the axes in 1/16384, with commas>"`: what it paints, in the form of `harfbuzz_driver.cc`, but for gradients, whose stops go from 0 to 1 here: a linear one is between
//! two points, and a sweep has its angles in degrees with the clock. It is null for a glyph without colors, and the last one is an error if there was one.

use std::io::{BufRead as _, Write as _};

use skrifa::bitmap::{BitmapData, BitmapGlyph};
use skrifa::color::{Brush, ColorPainter, ColorStop, CompositeMode, Extend, Transform};
use skrifa::instance::{LocationRef, NormalizedCoord};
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

fn list(numbers: &[f32]) -> String {
    let all: Vec<String> = numbers.iter().map(|n| format!("{n:?}")).collect();
    format!("[{}]", all.join(","))
}

impl Paints {
    fn add(&mut self, kind: &str, rest: &str) {
        let t = self.transforms.last().expect("the first one is never taken away");
        let place = list(&[t.xx, t.yx, t.xy, t.yy, t.dx, t.dy]);
        self.all.push(format!("[\"{kind}\",{place}{rest}]"));
    }

    fn color(&self, index: u16, alpha: f32) -> String {
        let [red, green, blue, own] = match index {
            0xFFFF => [0, 0, 0, 255],
            _ => self.palette.get(usize::from(index)).copied().unwrap_or_default(),
        };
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
        if let ["paint", path, glyph, places] = parts[..] {
            writeln!(output, "{}", paints(path, glyph.parse().expect("a glyph"), places)).expect("writing");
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
                            "{{\"strike\":{},\"size\":[{},{}],\"place\":[{},{},{}],\"pixels\":[{}]}}",
                            g.ppem_y,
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
