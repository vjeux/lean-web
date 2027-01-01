//! The pictures of libpng's `contrib/testpngs`, by how its own program `makepng` fills them (`makepngs.sh --small`, which calls `makepng --small --<gamma> [--tRNS] <color type> <bit depth>`; its comments
//! say what each picture has): every pixel of up to 8 bits once in a row, and others in 256 rows of 256. What a file has to show is what its name says, and of the file itself only one thing is asked:
//! eight with 16 bits are called `-tRNS` and have no such chunk, for the program that made them couldn't write it.

use anyhow::{Context as _, Result, ensure};

use crate::picture::Picture;

/// What a name says, `rgb-16-linear-tRNS`.
struct Named {
    color: Color,
    /// Bits of a sample.
    depth: u32,
    /// The gamma of the display that it is made for, 45455 where nothing else is said.
    gamma: f64,
    is_clear: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Color {
    Gray,
    GrayAlpha,
    Rgb,
    RgbAlpha,
    Palette,
}

impl Color {
    fn channels(self) -> usize {
        match self {
            Color::Gray | Color::Palette => 1,
            Color::GrayAlpha => 2,
            Color::Rgb => 3,
            Color::RgbAlpha => 4,
        }
    }
}

fn named(name: &str) -> Option<Named> {
    let (name, is_clear) = name.strip_suffix("-tRNS").map_or((name, false), |name| (name, true));
    // A display of an old Macintosh, one that is linear, and the one that the others are for.
    let gammas = [("-1.8", 65909.0), ("-linear", 100_000.0), ("-sRGB", 45455.0), ("", 45455.0)];
    let (name, gamma) = gammas.iter().find_map(|(end, gamma)| Some((name.strip_suffix(end)?, *gamma)))?;
    let (color, depth) = name.rsplit_once('-')?;
    let color = match color {
        "gray" => Color::Gray,
        "gray-alpha" => Color::GrayAlpha,
        "rgb" => Color::Rgb,
        "rgb-alpha" => Color::RgbAlpha,
        "palette" => Color::Palette,
        _ => return None,
    };
    Some(Named { color, depth: depth.parse().ok()?, gamma, is_clear })
}

/// Whether a file of `testpngs` is one of these.
pub fn is_one(name: &str) -> bool {
    named(name).is_some()
}

/// The picture by a name, and by whether the file has a color that lets everything through.
pub fn picture(name: &str, has_clear: bool) -> Result<Picture> {
    let Named { color, depth, gamma, is_clear } = named(name).context("not one of its names")?;
    ensure!(is_clear || !has_clear, "{name} has a chunk `tRNS`");
    let is_clear = has_clear;
    let bits = color.channels() as u32 * depth;
    let (width, height) = if bits <= 8 { (1usize << bits, 1) } else { (256, 256) };
    let palette = if color == Color::Palette { palette(depth, gamma) } else { Vec::new() };
    let whole = |v: u32| (v * 65535 / ((1 << depth) - 1)) as u16;
    // The color that lets everything through where the file says one: 1 in each byte.
    let one = 0x0101 & ((1u32 << depth) - 1);
    let mut samples = Vec::with_capacity(4 * width * height);
    for y in 0..height {
        for x in 0..width {
            let own = pixel(bits, x, y);
            if color == Color::Palette {
                let [r, g, b, alpha] = palette[own[0] as usize];
                // The last color has no transparency in the file: `npalette-1` are written.
                let alpha = if is_clear && own[0] as usize + 1 < palette.len() { alpha } else { 255 };
                samples.extend([r, g, b, alpha].map(|v| u16::from(v) * 257));
                continue;
            }
            let channels: Vec<u32> = match depth {
                16 => own.as_chunks::<2>().0.iter().map(|[a, b]| a << 8 | b).collect(),
                _ => own,
            };
            let (colors, alpha) = match color {
                Color::GrayAlpha | Color::RgbAlpha => {
                    (&channels[..channels.len() - 1], whole(channels[channels.len() - 1]))
                }
                _ => {
                    (&channels[..], if is_clear && channels.iter().all(|v| *v == one) { 0 } else { u16::MAX })
                }
            };
            let at = |i: usize| whole(colors[i % colors.len()]);
            samples.extend([at(0), at(1), at(2), alpha]);
        }
    }
    Ok(Picture { width, height, samples })
}

/// The bytes of a pixel, or its bits as one number where it has fewer than 8 (`generate_row`).
fn pixel(bits: u32, x: usize, y: usize) -> Vec<u32> {
    let byte = |v: usize| (v & 255) as u32;
    match bits {
        1 => vec![byte(x)],
        2 | 4 => vec![byte(x)],
        8 => vec![byte(x + 1)],
        16 => vec![byte(x), byte(x + y + 1)],
        _ if y == 0 => vec![byte(x); (bits / 8) as usize],
        _ => (0..(bits / 8) as usize).map(|k| byte(x + k * 2 * y + 1)).collect(),
    }
}

/// `generate_palette` with the table by which a color looks the same on each display: red, which lets everything through, and white for one bit. For more the colors lie between white, blue, red and
/// green, of which each has less transparency than the one behind it.
fn palette(depth: u32, gamma: f64) -> Vec<[u8; 4]> {
    let own = |v: u32| match v {
        0 | 255 => v as u8,
        _ => ((f64::from(v) / 255.0).powf(gamma / 45455.0) * 255.0 + 0.5) as u8,
    };
    if depth == 1 {
        return vec![[255, 0, 0, 0], [255; 4]];
    }
    let size = 1u32 << (depth / 2);
    let between = |x: u32, y: u32, [a, b, c, d]: [u32; 4]| {
        let along = |one: u32, other: u32| x * one + (size - x) * other;
        (size * size / 2 + along(a, b) * y + (size - y) * along(c, d)) / (size * size)
    };
    let mut all = vec![[0; 4]; (size * size) as usize];
    for (x, y) in (0..size).flat_map(|x| (0..size).map(move |y| (x, y))) {
        let color = [[0, 255, 0, 255], [255, 0, 0, 255], [0, 0, 255, 255]].map(|of| own(between(x, y, of)));
        let alpha = between(x, y, [0, 102, 204, 255]) as u8;
        all[(x + size * y) as usize] = [color[0], color[1], color[2], alpha];
    }
    all
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 066 FR10: names say the colors of libpng's test files: a row with every pixel, squares of 256, the color that lets everything through, and palettes, of which the last color is whole.
    #[test]
    fn names_say_the_pixels() {
        let gray = picture("gray-2-tRNS", true).unwrap();
        assert_eq!((gray.width, gray.height), (4, 1));
        assert_eq!(gray.bytes(), [0, 0, 0, 255, 85, 85, 85, 0, 170, 170, 170, 255, 255, 255, 255, 255]);
        let wide = picture("gray-alpha-16-linear", false).unwrap();
        assert_eq!(
            (wide.width, wide.height, &wide.samples[..8]),
            (256, 256, &[0, 0, 0, 0, 257, 257, 257, 257][..])
        );
        assert_eq!(wide.samples[4 * 256..4 * 256 + 4], [0x0103, 0x0103, 0x0103, 0x0507]);
        let palette = picture("palette-2-tRNS", true).unwrap().bytes();
        assert_eq!(palette[..8], [255, 255, 255, 255, 128, 128, 255, 230]);
        assert_eq!(palette[8..], [255, 128, 128, 179, 128, 128, 128, 255]);
        assert_eq!(picture("gray-16-tRNS", false).unwrap(), picture("gray-16", false).unwrap());
        assert!(picture("gray-16", true).is_err());
        assert!(is_one("rgb-alpha-8-1.8") && !is_one("ch1n3p04") && !is_one("makepngs"));
    }
}
