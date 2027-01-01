#![forbid(unsafe_code)]
//! What skrifa makes of the embedded bitmaps of a font (spec 064 FR21, FR5), for `fonts-check compare bitmaps`: Chromium takes bitmaps with this library, `bitmap_strikes().glyph_for_size`,
//! through Skia. `bitmaps.rs` compiles it with the pinned crates. Each line that it reads is a string of JSON, `"<path>|<pixels per em>|<glyphs>|<1 for colors>"`, and each answer a line with
//! a value for each glyph from 0 on: null where skrifa has no bitmap, or the size of the strike that it takes, the size of the image, where it is for text across, and its pixels from the
//! top as they are stored: of one bit, of 2, 4 or 8, or red, green, blue and alpha in one number; a file in PNG is its length.

use std::io::{BufRead as _, Write as _};

use skrifa::bitmap::{BitmapData, BitmapGlyph};
use skrifa::prelude::{GlyphId, Size};
use skrifa::{FontRef, MetadataProvider as _};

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
