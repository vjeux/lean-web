//! Blocks of the compressed formats that WebGPU has, by chance, for `cargo xtask differential shaders/blocks` (spec 067 FR8): what a shader reads of them in a browser is to be a number that the text allows.
//!
//! Without a GPU SwiftShader decodes them, for both browsers, and it rounds in ways of its own. Each is a row of `docs/disagreements.md`, and a `Rounding` here: a number that the text does not allow is known when it
//! is a whole number of the steps that SwiftShader rounds to, and no further away than the row says. Every other one is a difference.

use std::collections::BTreeMap;

use anyhow::{Context as _, Result, ensure};
use conformance::Worker;
use numbers::Random;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::browser::{Ended, Seen, ask};
use crate::decoder::{astc, hex, unhex};

/// How many blocks an image has along its rows, and how many rows of them.
const COLUMNS: usize = 32;
const ROWS: usize = 8;

/// How the numbers of a format are rounded where they are none that the text allows.
#[derive(Clone, Copy, Debug, PartialEq)]
struct Rounding {
    /// The row of `docs/disagreements.md`.
    name: &'static str,
    /// How many steps there are from 0 to 1.
    steps: f64,
    /// How many of them such a number is away at most.
    most: f64,
}

/// 8 bits as a number of `f32`: multiplied with the nearest number to 1/255, and so one unit in the last place away at most.
const BYTES: Rounding = Rounding { name: "khronos/division-by-255", steps: 255.0, most: 0.0001 };

/// BC1 to BC5: the 5 or 6 bits of an endpoint are 8 bits first (up to 0.72 of a step), and what is between two endpoints is cut to 8 bits (up to 2/3, or 6/7 with seven parts). An endpoint of -128 stays that
/// before it is interpolated, where the text has -127.
const fn cut(steps: f64, most: f64) -> Option<Rounding> {
    Some(Rounding { name: "khronos/bits-of-bc1-to-bc5", steps, most })
}

/// EAC: the 11 bits stand before zeros in 16, and the signed numbers are 4 of 1,023 greater, as the unsigned ones are of 2,047 by the text.
const fn before_zeros(steps: f64, most: f64) -> Option<Rounding> {
    Some(Rounding { name: "khronos/bits-of-eac", steps: steps / 32.0, most })
}

/// A format without its ending for sRGB.
struct Format {
    name: &'static str,
    /// The bytes of a block.
    size: usize,
    has_srgb: bool,
    rounding: Option<Rounding>,
}

const fn format(name: &'static str, size: usize, has_srgb: bool, rounding: Option<Rounding>) -> Format {
    Format { name, size, has_srgb, rounding }
}

/// All but ASTC. A format without a rounding has the numbers of the text, each bit of them.
const FORMATS: [Format; 18] = [
    format("bc1-rgba-unorm", 8, true, cut(255.0, 1.4)),
    format("bc2-rgba-unorm", 16, true, cut(255.0, 1.4)),
    format("bc3-rgba-unorm", 16, true, cut(255.0, 1.4)),
    format("bc4-r-unorm", 8, false, cut(255.0, 0.87)),
    format("bc4-r-snorm", 8, false, cut(127.0, 1.72)),
    format("bc5-rg-unorm", 16, false, cut(255.0, 0.87)),
    format("bc5-rg-snorm", 16, false, cut(127.0, 1.72)),
    format("bc6h-rgb-ufloat", 16, false, None),
    format("bc6h-rgb-float", 16, false, None),
    format("bc7-rgba-unorm", 16, true, Some(BYTES)),
    format("etc2-rgb8unorm", 8, true, Some(BYTES)),
    format("etc2-rgb8a1unorm", 8, true, Some(BYTES)),
    format("etc2-rgba8unorm", 16, true, Some(BYTES)),
    format("eac-r11unorm", 8, false, before_zeros(65_535.0, 1.0)),
    format("eac-r11snorm", 8, false, before_zeros(32_767.0, 5.0)),
    format("eac-rg11unorm", 16, false, before_zeros(65_535.0, 1.0)),
    format("eac-rg11snorm", 16, false, before_zeros(32_767.0, 5.0)),
    format("rgb9e5ufloat", 4, false, None),
];

/// ASTC of every size: the 16 bits of a number are rounded to the nearest 8 bits, or with sRGB to others than the highest 8, which are one step away.
const ASTC: Rounding = Rounding { name: "khronos/bits-of-astc", steps: 255.0, most: 0.51 };
const ASTC_SRGB: Rounding = Rounding { most: 1.03, ..ASTC };

/// The linear number for one of sRGB is worked out with less accuracy than `f32` has.
const SRGB: Rounding = Rounding { name: "khronos/colors-of-srgb", steps: 255.0, most: 0.03 };

/// How far a number that is rounded can be from a whole number of steps, for what its division loses, and for that formula.
const NEAR: f64 = 0.01;
const NEAR_SRGB: f64 = 0.03;

/// The number of sRGB for a linear one (Khronos Data Format Specification, §13.3.2).
fn encoded(x: f64) -> f64 {
    if x <= 0.003_130_8 { x * 12.92 } else { 1.055 * x.powf(1.0 / 2.4) - 0.055 }
}

/// An image of blocks.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Blocks {
    format: String,
    data: String,
}

impl Blocks {
    /// An image by chance, in one of the formats.
    pub fn new(random: &mut Random) -> Blocks {
        let sizes = astc::FOOTPRINTS.len();
        let which = random.below((FORMATS.len() + sizes) as u64) as usize;
        let mut byte = || (random.bits() >> 32) as u8;
        let is_srgb = byte() % 2 == 0;
        let count = COLUMNS * ROWS;
        let (name, has_srgb, data): (String, bool, Vec<u8>) = match FORMATS.get(which) {
            Some(own) => {
                (own.name.to_string(), own.has_srgb, (0..count * own.size).map(|_| byte()).collect())
            }
            None => {
                let size = astc::FOOTPRINTS[which - FORMATS.len()];
                // Of the blocks by chance most are illegal: these are one of eight here, and one of eight has one color.
                let mut block = || u128::from_le_bytes(std::array::from_fn(|_| byte()));
                let blocks = (0..count).flat_map(|i| {
                    let own = match i % 8 {
                        0 => block(),
                        1 => block() >> 12 << 12 | 0xDFC | (block() & 1) << 9,
                        _ => std::iter::repeat_with(&mut block)
                            .find(|own| astc::is_legal(*own, size))
                            .unwrap_or_default(),
                    };
                    own.to_le_bytes()
                });
                (format!("astc-{}x{}-unorm", size.0, size.1), true, blocks.collect())
            }
        };
        let end = if has_srgb && is_srgb { "-srgb" } else { "" };
        Blocks { format: format!("{name}{end}"), data: hex(&data) }
    }

    /// Blocks of a format, as digits.
    pub fn of(format: &str, data: &str) -> Result<Blocks> {
        let own = Blocks { format: format.into(), data: data.into() };
        let (_, _, size) = own.block()?;
        ensure!(
            !data.is_empty() && data.len().is_multiple_of(2 * size),
            "{} digits are no blocks of {format}",
            data.len()
        );
        Ok(own)
    }

    /// The size of a block in texels, and its bytes.
    fn block(&self) -> Result<(usize, usize, usize)> {
        if let Some((width, height)) = astc::footprint(&self.format) {
            return Ok((width, height, 16));
        }
        let own = FORMATS.iter().find(|own| self.name() == own.name);
        let size = own.with_context(|| format!("no format {}", self.format))?.size;
        Ok(if size == 4 { (1, 1, 4) } else { (4, 4, size) })
    }

    /// The format without the ending for sRGB.
    fn name(&self) -> &str {
        self.format.strip_suffix("-srgb").unwrap_or(&self.format)
    }

    /// Its format, all sizes of ASTC together.
    pub fn family(&self) -> String {
        match astc::footprint(&self.format) {
            Some(_) => format!("astc{}", if self.format.ends_with("-srgb") { "-srgb" } else { "" }),
            None => self.format.clone(),
        }
    }

    /// How many blocks it has.
    pub fn count(&self) -> usize {
        self.block().map_or(0, |(_, _, size)| self.data.len() / 2 / size)
    }

    /// The question for the page.
    pub fn question(&self) -> Value {
        let (width, height, size) = self.block().unwrap_or((1, 1, 1));
        // Only a case has fewer of them, one or two, and has them in one row.
        let columns = COLUMNS.min(self.count());
        let rows = self.count() / columns;
        json!({ "format": self.format, "width": columns * width, "height": rows * height, "columns": columns * size, "bytes": self.data })
    }

    /// How the numbers are rounded, a color of sRGB or another one.
    fn rounding(&self, is_color: bool) -> Option<Rounding> {
        if astc::footprint(&self.format).is_some() {
            return Some(if self.format.ends_with("-srgb") { ASTC_SRGB } else { ASTC });
        }
        let own = FORMATS.iter().find(|own| self.name() == own.name)?.rounding;
        // Of these the 8 bits are right, and what is made of them is not.
        if is_color && own == Some(BYTES) { Some(SRGB) } else { own }
    }

    /// The row that a number is known by which SwiftShader gives for one between two bounds.
    fn known(&self, component: usize, seen: f64, (low, high): (f64, f64)) -> Option<&'static str> {
        let is_srgb = self.format.ends_with("-srgb") && component < 3;
        let Rounding { name, steps, most } = self.rounding(is_srgb)?;
        let of = |x: f64| steps * if is_srgb { encoded(x) } else { x };
        let (seen, low, high) = (of(seen), of(low), of(high));
        let away = (low - seen).max(seen - high);
        let near = if is_srgb { NEAR_SRGB } else { NEAR };
        (away <= most && (seen - seen.round()).abs() <= near).then_some(name)
    }

    /// Compare the texels that a browser has with those that are allowed.
    pub fn compare(&self, seen: &Seen, program: &mut Worker) -> Result<Vec<(Ended, usize)>> {
        let all = |ended: Ended| Ok(vec![(ended, self.count())]);
        let Some(texels) = &seen.texels else {
            return all(Ended::Different(format!("no texels of {}: {:?}", self.format, seen.stopped)));
        };
        let (width, height, _) = self.block()?;
        let (texels, across) = (unhex(texels)?, COLUMNS * width);
        ensure!(texels.len() == 16 * width * height * self.count(), "{} bytes of texels", texels.len());
        // Block after block, as the Lean has them.
        let mut given = Vec::with_capacity(texels.len());
        for block in 0..self.count() {
            for y in 0..height {
                let first = ((block / COLUMNS * height + y) * across + block % COLUMNS * width) * 16;
                given.extend_from_slice(&texels[first..first + 16 * width]);
            }
        }
        let question =
            json!({ "ask": "texels", "format": self.format, "data": self.data, "given": hex(&given) });
        let answer = match ask(program, &question)? {
            Ok(answer) => answer,
            Err(why) => return all(Ended::Left(why)),
        };
        let wrong: Vec<Vec<i64>> = serde_json::from_value(answer["wrong"].clone())?;
        // The blocks with numbers that are known, by the last row that one of them has.
        let mut known: BTreeMap<i64, &'static str> = BTreeMap::new();
        for own in &wrong {
            let [block, texel, component, bits, ref bounds @ ..] = own[..] else {
                anyhow::bail!("`{own:?}` is no number of a texel")
            };
            let number = f64::from(f32::from_bits(u32::try_from(bits)?));
            // The bounds are there when what is allowed is a number, in units of 2^-24.
            let bounds = <[i64; 2]>::try_from(bounds)
                .ok()
                .map(|[a, b]| (a as f64 / 16_777_216.0, b as f64 / 16_777_216.0));
            let place = usize::try_from(component)?;
            if let Some(name) = bounds.and_then(|bounds| self.known(place, number, bounds)) {
                known.insert(block, name);
                continue;
            }
            let size = self.data.len() / self.count();
            let first = usize::try_from(block)? * size;
            return all(Ended::Different(format!(
                "{}: component {component} of texel {texel} in the block {} is {number}, and allowed is {bounds:?}",
                self.format,
                &self.data[first..first + size]
            )));
        }
        let mut rows: BTreeMap<&'static str, usize> = BTreeMap::new();
        known.values().for_each(|name| *rows.entry(*name).or_default() += 1);
        let alike = (Ended::Alike("numbers that are allowed"), self.count() - known.len());
        Ok(rows.into_iter().map(|(name, count)| (Ended::Known(name), count)).chain([alike]).collect())
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::*;

    /// spec 067 FR8: every format that WebGPU has in blocks comes, with whole blocks and rows, and an image is the same for its seed.
    #[test]
    fn images_have_every_format() {
        let mut formats = BTreeSet::new();
        for seed in 0..1_500 {
            let blocks = Blocks::new(&mut Random(seed));
            assert_eq!(blocks, Blocks::new(&mut Random(seed)));
            assert_eq!(blocks.count(), COLUMNS * ROWS, "{}", blocks.format);
            formats.insert(blocks.format);
        }
        let with_srgb = FORMATS.iter().filter(|own| own.has_srgb).count();
        assert_eq!(formats.len(), FORMATS.len() + with_srgb + 2 * astc::FOOTPRINTS.len());
    }

    /// spec 067 FR8, spec 004 FR6: a number is known where it is a whole number of steps and near. One between two steps, one that is further away, and any other number of a format whose numbers are exact are differences.
    #[test]
    fn only_roundings_are_known() {
        let is_known = |format: &str, component: usize, seen: f64, own: f64| {
            let of = Blocks { format: format.into(), data: String::new() };
            of.known(component, seen / 255.0, (own / 255.0, own / 255.0)).is_some()
        };
        assert!(is_known("bc1-rgba-unorm", 0, 74.0, 74.6) && !is_known("bc1-rgba-unorm", 0, 74.5, 74.6));
        assert!(!is_known("bc1-rgba-unorm", 0, 76.0, 74.5) && !is_known("bc4-r-unorm", 0, 74.0, 74.9));
        assert!(is_known("bc7-rgba-unorm", 0, 74.00002, 74.0) && !is_known("bc7-rgba-unorm", 0, 74.0, 74.6));
        assert!(!is_known("bc6h-rgb-float", 0, 74.0, 74.0001) && !is_known("rgb9e5ufloat", 0, 74.0, 74.0001));
        assert!(is_known("astc-4x4-unorm", 3, 112.0, 111.5) && !is_known("astc-4x4-unorm", 3, 113.0, 112.0));
        assert!(
            is_known("astc-4x4-unorm-srgb", 3, 113.0, 112.0)
                && !is_known("astc-4x4-unorm-srgb", 3, 114.0, 112.0)
        );
        // The alpha of a format with sRGB is no number of sRGB.
        assert!(!is_known("bc7-rgba-unorm-srgb", 3, 74.01, 74.0));
    }
}
