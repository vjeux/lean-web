//! Pictures as both sides give them: rows of pixels with red, green, blue and alpha, each from 0 to 65535.

use anyhow::{Result, ensure};

/// A picture, or a frame of one that moves.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Picture {
    pub width: usize,
    pub height: usize,
    /// Four numbers for each pixel. One of 8 bits is 257 times as large here.
    pub samples: Vec<u16>,
}

/// How two pictures of a size differ.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Difference {
    /// In how many pixels, and by how much at most, in steps of 8 bits, upwards.
    pub pixels: usize,
    pub most: u16,
}

impl Picture {
    /// From bytes as our program writes them: a byte for each sample, or two with the higher one first.
    pub fn of_bytes(width: usize, height: usize, bits: usize, bytes: &[u8]) -> Result<Picture> {
        let samples: Vec<u16> = match bits {
            8 => bytes.iter().map(|byte| u16::from(*byte) * 257).collect(),
            _ => bytes.as_chunks().0.iter().map(|two| u16::from_be_bytes(*two)).collect(),
        };
        ensure!(samples.len() == 4 * width * height, "{} samples for {width} by {height}", samples.len());
        Ok(Picture { width, height, samples })
    }

    pub fn pixels(&self) -> impl Iterator<Item = &[u16; 4]> {
        self.samples.as_chunks().0.iter()
    }

    /// The samples with 8 bits, each the nearest one.
    pub fn bytes(&self) -> Vec<u8> {
        self.samples.iter().map(|v| ((u32::from(*v) + 128) / 257) as u8).collect()
    }

    /// Whether a white page with it looks empty.
    pub fn is_blank(&self) -> bool {
        self.pixels().all(|pixel| pixel[3] == 0 || *pixel == [u16::MAX; 4])
    }

    /// The same picture with 8 bits for each sample, the nearest number each time.
    pub fn narrow(&self) -> Picture {
        Picture { samples: self.bytes().iter().map(|byte| u16::from(*byte) * 257).collect(), ..*self }
    }

    /// The same picture in the corner of a larger one, which lets everything through elsewhere.
    pub fn within(&self, width: usize, height: usize) -> Picture {
        let at = |x: usize, y: usize| {
            let is_there = x < self.width && y < self.height;
            if is_there { self.samples[4 * (y * self.width + x)..][..4].to_vec() } else { vec![0; 4] }
        };
        let samples = (0..height).flat_map(|y| (0..width).flat_map(move |x| at(x, y))).collect();
        Picture { width, height, samples }
    }

    /// The same picture further to the right and down, where all beyond its old edges is lost.
    pub fn moved(&self, right: usize, down: usize) -> Picture {
        let at = |x: usize, y: usize| {
            let from = (x >= right && y >= down).then(|| 4 * ((y - down) * self.width + x - right));
            from.map_or([0; 4].as_slice(), |from| &self.samples[from..from + 4])
        };
        let samples = (0..self.height).flat_map(|y| (0..self.width).flat_map(move |x| at(x, y))).copied();
        Picture { samples: samples.collect(), ..*self }
    }

    /// The same picture with the higher byte of each sample.
    pub fn cut(&self) -> Picture {
        Picture { samples: self.samples.iter().map(|v| v / 256 * 257).collect(), ..*self }
    }

    /// The same, in which what lets everything through has no color.
    pub fn emptied(&self) -> Picture {
        let of = |pixel: &[u16; 4]| if pixel[3] / 256 == 0 { [0; 4] } else { *pixel };
        Picture { samples: self.cut().pixels().flat_map(of).collect(), ..*self }
    }

    /// What is seen of it on an opaque ground, with the nearest of 8 bits.
    pub fn on(&self, ground: [u8; 3]) -> Picture {
        let on = |pixel: &[u16; 4]| {
            let alpha = u64::from(pixel[3]);
            let of = |i: usize| {
                let all = u64::from(pixel[i]) * alpha + u64::from(ground[i]) * 257 * (65535 - alpha);
                (all + 65535 * 257 / 2) / (65535 * 257) * 257
            };
            [of(0) as u16, of(1) as u16, of(2) as u16, u16::MAX]
        };
        Picture { samples: self.pixels().flat_map(on).collect(), ..*self }
    }

    /// What is seen of it on an opaque black ground, as Wuffs draws: each color is cut to what 16 bits have for it.
    pub fn on_black(&self) -> Picture {
        let on = |pixel: &[u16; 4]| {
            let alpha = u32::from(pixel[3]);
            let of = |v: u16| (u32::from(v) * alpha / 65535 / 256 * 257) as u16;
            [of(pixel[0]), of(pixel[1]), of(pixel[2]), u16::MAX]
        };
        Picture { samples: self.pixels().flat_map(on).collect(), ..*self }
    }

    /// How many pixels have a sample that is off by more than so many steps of 8 bits, if both have one size.
    pub fn far(&self, other: &Picture, most: u16) -> Option<usize> {
        let is_far =
            |(a, b): (&[u16; 4], &[u16; 4])| a.iter().zip(b).any(|(a, b)| a.abs_diff(*b) > most * 257);
        let is_one_size = (self.width, self.height) == (other.width, other.height);
        is_one_size.then(|| self.pixels().zip(other.pixels()).filter(|pair| is_far(*pair)).count())
    }

    /// What is seen to be another color. Nobody sees which color a pixel has that lets everything through.
    pub fn difference(&self, other: &Picture) -> Option<Difference> {
        if (self.width, self.height) != (other.width, other.height) {
            return None;
        }
        let mut all = Difference::default();
        for (a, b) in self.pixels().zip(other.pixels()) {
            if a[3] == 0 && b[3] == 0 {
                continue;
            }
            let own = a.iter().zip(b).map(|(a, b)| a.abs_diff(*b)).max().unwrap_or(0);
            if own > 0 {
                all.pixels += 1;
                all.most = all.most.max(own.div_ceil(257));
            }
        }
        Some(all)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 066 FR10: samples of 8 and 16 bits mean the same colors, and a difference says in how many pixels it is and how large.
    #[test]
    fn pictures_differ_by_what_is_seen() {
        let own = Picture::of_bytes(2, 1, 8, &[255, 0, 1, 255, 9, 9, 9, 0]).unwrap();
        let wide =
            Picture::of_bytes(2, 1, 16, &[255, 255, 0, 0, 1, 1, 255, 255, 7, 7, 7, 7, 7, 7, 0, 0]).unwrap();
        assert_eq!(own.difference(&wide), Some(Difference::default()));
        assert_eq!(own.bytes(), [255, 0, 1, 255, 9, 9, 9, 0]);
        let other = Picture::of_bytes(2, 1, 8, &[255, 0, 4, 255, 9, 9, 9, 1]).unwrap();
        assert_eq!(own.difference(&other), Some(Difference { pixels: 2, most: 3 }));
        assert_eq!(own.difference(&Picture::default()), None);
        assert!(Picture::of_bytes(2, 2, 8, &[0; 4]).is_err());
        assert!(
            !own.is_blank()
                && Picture::of_bytes(2, 1, 8, &[255, 255, 255, 255, 1, 2, 3, 0]).unwrap().is_blank()
        );
        let two = Picture::of_bytes(1, 1, 16, &[1, 0x81, 1, 0x82, 0, 0, 255, 255]).unwrap();
        assert_eq!(two.narrow().samples, [257, 514, 0, 65535]);
        let drawn =
            Picture::of_bytes(3, 1, 8, &[9, 8, 7, 255, 9, 8, 7, 0, 255, 128, 1, 128]).unwrap().on_black();
        assert_eq!(drawn.bytes(), [9, 8, 7, 255, 0, 0, 0, 255, 128, 64, 0, 255]);
        let half = Picture::of_bytes(2, 1, 8, &[200, 0, 0, 128, 9, 8, 7, 0]).unwrap();
        assert_eq!(half.on([10, 100, 250]).bytes(), [105, 50, 125, 255, 10, 100, 250, 255]);
        assert_eq!(half.emptied().bytes(), [200, 0, 0, 128, 0, 0, 0, 0]);
        assert_eq!(two.cut().samples, [257, 257, 0, 65535]);
        assert_eq!(half.within(1, 2).bytes(), [200, 0, 0, 128, 0, 0, 0, 0]);
        assert_eq!(half.moved(1, 0).bytes(), [0, 0, 0, 0, 200, 0, 0, 128]);
        assert!(half.moved(0, 1).is_blank() && half.moved(0, 0) == half);
    }
}
