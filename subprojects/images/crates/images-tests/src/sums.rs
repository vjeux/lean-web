//! The sums that others give in the place of pictures: Wuffs the CRC-32 of a picture in its own form, and libjpeg-turbo the MD5 of a file that its program writes.

use anyhow::{Context as _, Result, ensure};
use flate2::Crc;
use serde::{Deserialize, Serialize};

use crate::picture::Picture;

/// The CRC-32 of a picture, or of frames with when each one ends, in Wuffs' form NIA with 8 bits for a sample (its `doc/spec/nie-spec.md`), as eight digits. How often it is shown, 0 for without an end, is 0 for a still one, too.
pub fn nia(frames: &[(u64, Picture)], width: usize, height: usize, loops: u32) -> String {
    let mut sum = Crc::new();
    let head = |kind: u8| {
        let sizes = [(width as u32).to_le_bytes(), (height as u32).to_le_bytes()].concat();
        [&[0x6e, 0xc3, 0xaf, kind, 0xff, b'b', b'n', b'4'][..], &sizes].concat()
    };
    sum.update(&head(b'A'));
    for (end, picture) in frames {
        sum.update(&end.to_le_bytes());
        sum.update(&head(b'E'));
        let mut bytes = picture.bytes();
        bytes.as_chunks_mut::<4>().0.iter_mut().for_each(|pixel| pixel.swap(0, 2));
        sum.update(&bytes);
        if width % 2 == 1 && height % 2 == 1 {
            sum.update(&[0; 4]);
        }
    }
    sum.update(&if frames.len() <= 1 { 0 } else { loops }.to_le_bytes());
    sum.update(&[0, 0, 0, 0x80]);
    format!("{:08x}", sum.sum())
}

/// Which part of a picture libjpeg-turbo's program `djpeg` was asked for.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Cut {
    Whole,
    /// Without these rows, the last one too (`-skip`).
    Without(usize, usize),
    /// So many columns and rows from a place on (`-crop`). It begins with a whole unit of the file, which has 16 columns here, and ends where it was asked to.
    Part([usize; 4]),
}

impl Cut {
    /// From the end of the name of a sum: `SKIP15_31`, `CROP53x53_4_4`.
    pub fn of(name: &str) -> Result<Cut> {
        let numbers = |text: &str| -> Result<Vec<usize>> {
            text.split(['x', '_']).map(|part| part.parse().context("no number")).collect()
        };
        if let Some((_, rest)) = name.split_once("SKIP") {
            let all = numbers(rest)?;
            ensure!(all.len() == 2, "{name}");
            return Ok(Cut::Without(all[0], all[1]));
        }
        if let Some((_, rest)) = name.split_once("CROP") {
            return Ok(Cut::Part(numbers(rest)?.try_into().ok().with_context(|| name.to_string())?));
        }
        Ok(Cut::Whole)
    }
}

/// The MD5 of a picture without alpha as a file of Netpbm's form P6, as `djpeg` writes it: a byte for each sample, or two, the higher one first, where samples have more than 8 bits.
/// The MD5 of a picture in Netpbm's form PAM with alpha and 8 bits for a sample, as `WritePPMPAM` of libwebp's `imageio/image_enc.c` writes it.
pub fn pam(picture: &Picture) -> String {
    let mut file = format!(
        "P7\nWIDTH {}\nHEIGHT {}\nDEPTH 4\nMAXVAL 255\nTUPLTYPE RGB_ALPHA\nENDHDR\n",
        picture.width, picture.height
    )
    .into_bytes();
    file.extend(picture.pixels().flat_map(|pixel| pixel.map(|v| (v / 257) as u8)));
    pdf_text::md5(&file).iter().map(|byte| format!("{byte:02x}")).collect()
}

pub fn ppm(picture: &Picture, bits: usize, cut: Cut) -> String {
    let (width, height) = (picture.width, picture.height);
    let (columns, rows) = match cut {
        Cut::Whole => (0..width, (0..height).collect::<Vec<_>>()),
        Cut::Without(first, last) => {
            (0..width, (0..height).filter(|y| !(first..=last).contains(y)).collect())
        }
        Cut::Part([w, h, x, y]) => (x / 16 * 16..(x + w).min(width), (y..(y + h).min(height)).collect()),
    };
    let mut file = format!("P6\n{} {}\n{}\n", columns.len(), rows.len(), (1u32 << bits) - 1).into_bytes();
    let pixels: Vec<&[u16; 4]> = picture.pixels().collect();
    for y in rows {
        for pixel in &pixels[y * width..][columns.clone()] {
            for v in &pixel[..3] {
                if bits > 8 {
                    file.extend(v.to_be_bytes());
                } else {
                    file.push((v / 257) as u8);
                }
            }
        }
    }
    pdf_text::md5(&file).iter().map(|byte| format!("{byte:02x}")).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 066 FR10: libjpeg-turbo's sums are of a file with a head and three samples for each pixel, of which some can be left out.
    #[test]
    fn sums_are_of_a_file_that_djpeg_writes() {
        let bytes: Vec<u8> = (0..36u8).flat_map(|i| [i, i, i, 255]).collect();
        let picture = Picture::of_bytes(18, 2, 8, &bytes).unwrap();
        let sum = |head: &str, pixels: &[u8]| {
            let file = [head.as_bytes(), &pixels.iter().flat_map(|i| [*i; 3]).collect::<Vec<_>>()].concat();
            pdf_text::md5(&file).iter().map(|byte| format!("{byte:02x}")).collect::<String>()
        };
        let all: Vec<u8> = (0..36).collect();
        assert_eq!(ppm(&picture, 8, Cut::of("EXAMPLE_DECOMPRESS").unwrap()), sum("P6\n18 2\n255\n", &all));
        let without = Cut::of("420_ISLOW_SKIP1_7").unwrap();
        assert_eq!(ppm(&picture, 8, without), sum("P6\n18 1\n255\n", &all[..18]));
        let part = Cut::of("420_CROP1x5_17_1").unwrap();
        assert_eq!(ppm(&picture, 8, part), sum("P6\n2 1\n255\n", &all[34..]));
        let wide = Picture::of_bytes(1, 1, 16, &[1, 2, 3, 4, 5, 6, 255, 255]).unwrap();
        let file = [&b"P6\n1 1\n4095\n"[..], &[1, 2, 3, 4, 5, 6]].concat();
        let digits: String = pdf_text::md5(&file).iter().map(|byte| format!("{byte:02x}")).collect();
        assert_eq!(ppm(&wide, 12, Cut::Whole), digits);
        assert!(Cut::of("SKIP1").is_err() && Cut::of("CROP1x2_3").is_err());
    }

    /// spec 066 FR10: the still image that the page about NIE prints, as a file of NIA with one frame.
    #[test]
    fn sums_are_of_wuffs_own_form() {
        let row = [0, 0, 255, 255, 255, 255, 255, 255, 255, 0, 0, 255];
        let picture = Picture::of_bytes(3, 2, 8, &[row, row].concat()).unwrap();
        let mut file = vec![0x6e, 0xc3, 0xaf, 0x41, 0xff, 0x62, 0x6e, 0x34, 3, 0, 0, 0, 2, 0, 0, 0];
        file.extend([0; 8]);
        file.extend([0x6e, 0xc3, 0xaf, 0x45, 0xff, 0x62, 0x6e, 0x34, 3, 0, 0, 0, 2, 0, 0, 0]);
        let printed = [0xff, 0, 0, 0xff, 0xff, 0xff, 0xff, 0xff, 0, 0, 0xff, 0xff];
        file.extend([printed, printed].concat());
        file.extend([0, 0, 0, 0, 0, 0, 0, 0x80]);
        let mut sum = Crc::new();
        sum.update(&file);
        assert_eq!(nia(&[(0, picture)], 3, 2, 7), format!("{:08x}", sum.sum()));
    }
}
