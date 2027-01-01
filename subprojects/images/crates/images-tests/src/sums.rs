//! The sums that Wuffs gives in the place of pictures: the CRC-32 of a picture in its own form.

use flate2::Crc;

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

#[cfg(test)]
mod tests {
    use super::*;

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
