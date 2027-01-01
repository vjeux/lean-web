//! What Firefox's own programs in C++ ask of their files (`image/test/gtest/`): `Common.cpp` has a function for each, with its size, one color or none, and how many frames it has, and some of the tests know what each frame shows.
//! Every color is one that `TestDecoders.cpp` holds the decoder's pixels to.

use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, ensure};
use serde::{Deserialize, Serialize};

const GREEN: [u8; 4] = [0, 0xff, 0, 0xff];
const RED: [u8; 4] = [0xff, 0, 0, 0xff];
const GRAY: [u8; 4] = [0x7f, 0x7f, 0x7f, 0xff];
const CLEAR: [u8; 4] = [0; 4];

/// What a picture shows: one color, and in a part of it another one.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Painted {
    pub width: usize,
    pub height: usize,
    pub ground: [u8; 4],
    /// The columns from the left and the rows from the top on that have another color, and how many they are of each.
    pub parts: Vec<([usize; 4], [u8; 4])>,
}

impl Painted {
    fn plain(width: usize, height: usize, ground: [u8; 4]) -> Painted {
        Painted { width, height, ground, parts: Vec::new() }
    }

    fn with(mut self, part: [usize; 4], color: [u8; 4]) -> Painted {
        self.parts.push((part, color));
        self
    }

    /// The samples, row by row.
    pub fn bytes(&self) -> Vec<u8> {
        let of = |x: usize, y: usize| {
            let is_in = |part: &[usize; 4]| {
                (part[0]..part[0] + part[2]).contains(&x) && (part[1]..part[1] + part[3]).contains(&y)
            };
            self.parts.iter().rev().find(|(part, _)| is_in(part)).map_or(self.ground, |(_, color)| *color)
        };
        (0..self.height).flat_map(|y| (0..self.width).flat_map(move |x| of(x, y))).collect()
    }
}

/// What the tests know of a file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Known {
    /// It can't be decoded.
    Broken,
    /// What an element shows of it, and how far a sample may be off.
    Shows(Painted, u16),
    /// What each of its frames shows.
    Frames(Vec<Painted>, u16),
    /// How large an element is that shows it.
    Element([usize; 2]),
}

/// The functions whose files have four stripes of 25 rows, for a test that makes them smaller (`CheckDownscaleDuringDecode`).
const STRIPES: &str = "Downscaled";

/// Every file that the tests know something of.
pub fn files(folder: &Path) -> Result<Vec<(PathBuf, Known)>> {
    let path = folder.join("Common.cpp");
    let text = std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
    let all: Vec<(PathBuf, Known)> = cases(&text)?
        .into_iter()
        .filter_map(|(name, known)| {
            let path = folder.join(name);
            path.is_file().then_some((path, known))
        })
        .collect();
    ensure!(all.len() > 50, "{} files in {}", all.len(), path.display());
    Ok(all)
}

/// The functions of `Common.cpp` that describe a file.
fn cases(text: &str) -> Result<Vec<(String, Known)>> {
    let mut all = Vec::new();
    for own in text.split("\nImageTestCase ").skip(1) {
        let (name, body) = own.split_once('(').context("a function without arguments")?;
        let body = body.split_once("\n}").context("a function without an end")?.0;
        all.extend(case(name, body).with_context(|| format!("in `{name}`"))?);
    }
    Ok(all)
}

fn case(name: &str, body: &str) -> Result<Vec<(String, Known)>> {
    let file = body.split('"').nth(1).context("no file")?;
    let (width, height) = size(body).context("no size")?;
    if body.contains("TEST_CASE_HAS_ERROR") {
        return Ok(vec![(file.to_string(), Known::Broken)]);
    }
    // Firefox makes an icon from the largest of its images and has others for the alpha of a bitmap in it: only where a test looks at the pixels something is known. Of a picture that is turned the size is that behind the turn.
    let is_unknown =
        body.contains("TEST_CASE_IGNORE_OUTPUT") || name.starts_with("RLE") || name.contains("Perf");
    let is_odd = ["ProgressiveJXL", "LongAnimated", "TransparentIfWithinICO", "MultipleSizes"];
    if is_unknown || is_odd.iter().any(|odd| name.starts_with(odd) || name.contains(odd)) {
        return Ok(Vec::new());
    }
    // A program that asks for the color of a screen allows one step everywhere, and a few files have a color that is off by that itself.
    let most = 1;
    let plain = |color| Painted::plain(width, height, color);
    let known = if name.starts_with(STRIPES) {
        let stripe = |top| [0, top, width, 25];
        // `downscaled-lossy.webp` and the others that lose something are far off where two stripes meet.
        ensure!((width, height) == (100, 100), "another size than that of the stripes");
        if file.contains("lossy") || [".jpg", ".avif", ".jxl", ".webp"].iter().any(|end| file.ends_with(end))
        {
            return Ok(Vec::new());
        }
        Known::Shows(plain(GREEN).with(stripe(25), RED).with(stripe(75), RED), 0)
    } else if name.starts_with("BlendAnimated") {
        // `CheckFrameAnimatorBlendResults`: red with a hole in the corner, which the second frame fills.
        let corner = [0, 0, 50, 50];
        let most = if file.ends_with("avif") { 2 } else { 1 };
        Known::Frames(vec![plain(RED).with(corner, CLEAR), plain(RED).with(corner, GREEN)], most)
    } else if name.starts_with("GreenFirstFrameAnimated") {
        // `CheckAnimationDecoderResults`.
        Known::Frames(vec![plain(GREEN), plain(GRAY)], most)
    } else if name == "ExifResolutionTestCase" {
        // The test `ExifResolutionEven`: two pixels for each one of CSS.
        Known::Element([width / 2, height / 2])
    } else if name == "FirstFramePaddingGIFTestCase" {
        // The tests ask only whether something of it is clear.
        return Ok(Vec::new());
    } else {
        Known::Shows(plain(color(body).unwrap_or(GREEN)), most)
    };
    Ok(vec![(file.to_string(), known)])
}

/// The size in `IntSize(100, 50)`, the first one of a function.
fn size(body: &str) -> Option<(usize, usize)> {
    let (width, height) = body.split_once("IntSize(")?.1.split_once(')')?.0.split_once(',')?;
    Some((width.trim().parse().ok()?, height.trim().parse().ok()?))
}

/// The color in `mColor = BGRAColor(0x00, 0xFF, 0x00, 0x80)`, blue first; green where none is said.
fn color(body: &str) -> Option<[u8; 4]> {
    let own = body.split_once("mColor = BGRAColor")?.1;
    if own.starts_with("::Transparent") {
        return Some(CLEAR);
    }
    let all: Vec<u8> = own
        .strip_prefix('(')?
        .split_once(')')?
        .0
        .split(',')
        .map(|part| u8::from_str_radix(part.trim().trim_start_matches("0x"), 16).ok())
        .collect::<Option<_>>()?;
    let [blue, green, red, alpha] = all[..] else { return None };
    Some([red, green, blue, alpha])
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 066 FR10: a function says which color a file has, or that it is broken, and the tests that know more of a file are found by its name.
    #[test]
    fn functions_describe_files() {
        let text = "#include \"x\"\nImageTestCase GreenPNGTestCase() {\n  return ImageTestCase(\"green.png\", \"image/png\", IntSize(2, 1));\n}\n\nImageTestCase TransparentPNGTestCase() {\n  auto testCase = ImageTestCase(\"half.png\", \"image/png\",\n IntSize(1, 1), TEST_CASE_IS_TRANSPARENT);\n  testCase.mColor = BGRAColor(0x01, 0xFF, 0x00, 0x80);\n  return testCase;\n}\n\n\
                    ImageTestCase TransparentGIFTestCase() {\n  auto testCase = ImageTestCase(\"clear.gif\", \"image/gif\", IntSize(1, 1));\n  testCase.mColor = BGRAColor::Transparent();\n}\n\nImageTestCase CorruptTestCase() {\n  return ImageTestCase(\"corrupt.jpg\", \"image/jpeg\", IntSize(1, 1),\n TEST_CASE_HAS_ERROR);\n}\n\n\
                    ImageTestCase BlendAnimatedPNGTestCase() {\n  return ImageTestCase(\"blend.png\", \"image/png\", IntSize(60, 50));\n}\n\nImageTestCase LargeWebPTestCase() {\n  return ImageTestCase(\"large.webp\", \"image/webp\", IntSize(9, 9), TEST_CASE_IGNORE_OUTPUT);\n}\n";
        let all = cases(text).unwrap();
        let names: Vec<&str> = all.iter().map(|(name, _)| name.as_str()).collect();
        assert_eq!(names, ["green.png", "half.png", "clear.gif", "corrupt.jpg", "blend.png"]);
        let Known::Shows(green, 1) = &all[0].1 else { panic!("{:?}", all[0]) };
        assert_eq!(green.bytes(), [0, 255, 0, 255, 0, 255, 0, 255]);
        assert_eq!(all[1].1, Known::Shows(Painted::plain(1, 1, [0, 0xff, 1, 0x80]), 1));
        assert_eq!(all[2].1, Known::Shows(Painted::plain(1, 1, CLEAR), 1));
        assert_eq!(all[3].1, Known::Broken);
        let Known::Frames(frames, 1) = &all[4].1 else { panic!("{:?}", all[4]) };
        let pixels: Vec<Vec<u8>> = frames.iter().map(Painted::bytes).collect();
        assert_eq!((pixels[0][..4].to_vec(), pixels[1][..4].to_vec()), (CLEAR.to_vec(), GREEN.to_vec()));
        assert_eq!(
            (pixels[0][200..204].to_vec(), pixels[1][200..204].to_vec()),
            (RED.to_vec(), RED.to_vec())
        );
        assert!(cases("x\nImageTestCase A() {\n  return x;\n}\n").is_err());
    }
}
