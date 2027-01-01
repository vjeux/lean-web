//! The pictures of PngSuite, as its author has them: for each file a list with the red, the green, the blue and the alpha of its pixels, up to 255, or up to 65535 where the file has 16 bits.

use anyhow::{Context as _, Result, ensure};

use crate::picture::Picture;

/// The picture of a list, by the size and the number of bits that the file says in its header.
pub fn read(list: &str, file: &[u8]) -> Result<Picture> {
    let numbers: Vec<u16> = serde_json::from_str(list).context("no list of numbers")?;
    let side = |at: usize| -> Result<usize> {
        let four = file.get(at..at + 4).context("a file without a header")?;
        Ok(u32::from_be_bytes(four.try_into()?) as usize)
    };
    let (width, height) = (side(16)?, side(20)?);
    ensure!(numbers.len() == 4 * width * height, "{} numbers for {width} by {height}", numbers.len());
    let is_wide = file.get(24) == Some(&16);
    let samples = if is_wide { numbers } else { numbers.iter().map(|v| v * 257).collect() };
    Ok(Picture { width, height, samples })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 066 FR10: a list has four numbers for each pixel of the file, which are up to 65535 where that has 16 bits.
    #[test]
    fn lists_are_pictures() {
        let file = |depth: u8| [&[0; 16][..], &[0, 0, 0, 1, 0, 0, 0, 1, depth]].concat();
        assert_eq!(read("[1, 2, 3, 255]", &file(8)).unwrap().samples, [257, 514, 771, 65535]);
        assert_eq!(read("[1, 2, 3, 65535]", &file(16)).unwrap().samples, [1, 2, 3, 65535]);
        assert!(read("[1, 2, 3]", &file(8)).is_err());
        assert!(read("[]", &[]).is_err());
    }
}
