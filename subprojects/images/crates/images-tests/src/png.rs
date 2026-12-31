//! A reader of PNG for the pictures that others give as the right ones. It has nothing in common with `Images.Png`, and knows only what such files have: it stops at what is wrong.

use std::io::Read as _;

use anyhow::{Context as _, Result, bail, ensure};

use crate::picture::Picture;

const SIGNATURE: &[u8] = b"\x89PNG\r\n\x1a\n";

/// Where the pixels of each pass of an interlaced image begin, and how far they are from each other, across and down (PNG 3 §8.2).
const PASSES: [(usize, usize, usize, usize); 7] =
    [(0, 0, 8, 8), (4, 0, 8, 8), (0, 4, 4, 8), (2, 0, 4, 4), (0, 2, 2, 4), (1, 0, 2, 2), (0, 1, 1, 2)];

pub fn read(file: &[u8]) -> Result<Picture> {
    ensure!(file.starts_with(SIGNATURE), "it is no PNG");
    let (mut header, mut colors, mut clear, mut data) = (None, Vec::new(), None, Vec::new());
    let mut rest = &file[SIGNATURE.len()..];
    loop {
        let (size, behind) = rest.split_first_chunk::<4>().context("it ends without IEND")?;
        let (name, behind) = behind.split_first_chunk::<4>().context("a chunk without a name")?;
        let size = u32::from_be_bytes(*size) as usize;
        let own = behind.get(..size).context("a chunk that is cut off")?;
        rest = behind.get(size + 4..).context("a chunk without a check value")?;
        match name {
            b"IHDR" => header = Some(<[u8; 13]>::try_from(own).context("a header of another size")?),
            b"PLTE" => colors = own.as_chunks().0.to_vec(),
            b"tRNS" => clear = Some(own.to_vec()),
            b"IDAT" => data.extend_from_slice(own),
            b"IEND" => break,
            _ => {}
        }
    }
    let header = header.context("no header")?;
    let number = |at: usize| u32::from_be_bytes(header[at..at + 4].try_into().expect("four bytes")) as usize;
    let (width, height, depth, kind) = (number(0), number(4), usize::from(header[8]), header[9]);
    let channels = match kind {
        0 | 3 => 1,
        2 => 3,
        4 => 2,
        6 => 4,
        other => bail!("the color type {other}"),
    };
    let mut lines = Vec::new();
    flate2::read::ZlibDecoder::new(&data[..]).read_to_end(&mut lines).context("inflating it")?;
    let mut picture = Picture { width, height, samples: vec![0; 4 * width * height] };
    let passes = if header[12] == 0 { &[(0, 0, 1, 1)][..] } else { &PASSES[..] };
    let mut lines = &lines[..];
    for &(x0, y0, dx, dy) in passes {
        let (across, down) = ((width.max(x0) - x0).div_ceil(dx), (height.max(y0) - y0).div_ceil(dy));
        if across == 0 {
            continue;
        }
        let (bytes, apart) = ((across * channels * depth).div_ceil(8), (channels * depth).div_ceil(8));
        let mut above = vec![0u8; bytes];
        for r in 0..down {
            let (kind_of, behind) = lines.split_first().context("too few lines")?;
            let mut line = behind.get(..bytes).context("a line that is cut off")?.to_vec();
            lines = &behind[bytes..];
            undo(*kind_of, &mut line, &above, apart)?;
            for c in 0..across {
                let sample = |k: usize| {
                    let at = (c * channels + k) * depth;
                    match depth {
                        16 => u16::from_be_bytes([line[at / 8], line[at / 8 + 1]]),
                        _ => u16::from(line[at / 8] >> (8 - depth - at % 8)) & ((1 << depth) - 1),
                    }
                };
                let pixel = color(kind, depth, &sample, &colors, clear.as_deref())?;
                let at = 4 * ((y0 + r * dy) * width + x0 + c * dx);
                picture.samples[at..at + 4].copy_from_slice(&pixel);
            }
            above = line;
        }
    }
    Ok(picture)
}

/// Undo the filter of a line (PNG 3 §9.2).
fn undo(kind: u8, line: &mut [u8], above: &[u8], apart: usize) -> Result<()> {
    for i in 0..line.len() {
        let left = if i < apart { 0 } else { line[i - apart] };
        let (up, corner) = (above[i], if i < apart { 0 } else { above[i - apart] });
        let guess = match kind {
            0 => 0,
            1 => left,
            2 => up,
            3 => ((u16::from(left) + u16::from(up)) / 2) as u8,
            4 => {
                let (a, b, c) = (i16::from(left), i16::from(up), i16::from(corner));
                let (pa, pb, pc) = ((b - c).abs(), (a - c).abs(), (a + b - 2 * c).abs());
                if pa <= pb && pa <= pc {
                    left
                } else if pb <= pc {
                    up
                } else {
                    corner
                }
            }
            other => bail!("the filter {other}"),
        };
        line[i] = line[i].wrapping_add(guess);
    }
    Ok(())
}

/// A pixel from its samples: one of a palette by its place, and all others by their share of the largest number.
fn color(
    kind: u8,
    depth: usize,
    sample: &dyn Fn(usize) -> u16,
    colors: &[[u8; 3]],
    clear: Option<&[u8]>,
) -> Result<[u16; 4]> {
    let most = ((1u32 << depth) - 1) as u16;
    let whole = |v: u16| (u32::from(v) * 65535 / u32::from(most)) as u16;
    // The one color that lets everything through, by its samples.
    let is_clear = |own: &[u16]| {
        let named = clear.map(|all| all.as_chunks().0.iter().map(|two| u16::from_be_bytes(*two)));
        named.is_some_and(|named| named.eq(own.iter().copied()))
    };
    let shown = |is_clear: bool| if is_clear { 0 } else { u16::MAX };
    Ok(match kind {
        0 => [whole(sample(0)), whole(sample(0)), whole(sample(0)), shown(is_clear(&[sample(0)]))],
        2 => {
            let own = [sample(0), sample(1), sample(2)];
            [whole(own[0]), whole(own[1]), whole(own[2]), shown(is_clear(&own))]
        }
        3 => {
            let i = usize::from(sample(0));
            let [r, g, b] = *colors.get(i).context("an index beyond the palette")?;
            let alpha = clear.and_then(|all| all.get(i)).copied().unwrap_or(255);
            [r, g, b, alpha].map(|v| u16::from(v) * 257)
        }
        4 => [whole(sample(0)), whole(sample(0)), whole(sample(0)), whole(sample(1))],
        _ => [whole(sample(0)), whole(sample(1)), whole(sample(2)), whole(sample(3))],
    })
}

#[cfg(test)]
mod tests {
    use std::io::Write as _;

    use super::*;

    fn file(header: [u8; 5], width: u32, height: u32, before: &[(&[u8; 4], &[u8])], lines: &[u8]) -> Vec<u8> {
        let mut out = SIGNATURE.to_vec();
        let mut chunk = |name: &[u8; 4], data: &[u8]| {
            out.extend((data.len() as u32).to_be_bytes());
            out.extend(name);
            out.extend(data);
            out.extend([0; 4]);
        };
        chunk(b"IHDR", &[&width.to_be_bytes()[..], &height.to_be_bytes(), &header].concat());
        before.iter().for_each(|(name, data)| chunk(name, data));
        let mut packed = flate2::write::ZlibEncoder::new(Vec::new(), flate2::Compression::default());
        packed.write_all(lines).unwrap();
        chunk(b"IDAT", &packed.finish().unwrap());
        chunk(b"IEND", &[]);
        out
    }

    /// spec 066 FR10: a picture of a palette with its transparent colors, one of a bit for each pixel, and one with 16 bits and a color that lets everything through.
    #[test]
    fn colors_are_read() {
        let own = file(
            [2, 3, 0, 0, 0],
            2,
            1,
            &[(b"PLTE", &[1, 2, 3, 4, 5, 6]), (b"tRNS", &[9])],
            &[0, 0b0100_0000],
        );
        assert_eq!(read(&own).unwrap().bytes(), [4, 5, 6, 255, 1, 2, 3, 9]);
        let own = file([1, 0, 0, 0, 0], 3, 1, &[], &[0, 0b1010_0000]);
        assert_eq!(read(&own).unwrap().bytes(), [255, 255, 255, 255, 0, 0, 0, 255, 255, 255, 255, 255]);
        let own = file([16, 2, 0, 0, 0], 1, 1, &[(b"tRNS", &[0, 1, 0, 2, 0, 3])], &[0, 0, 1, 0, 2, 0, 3]);
        assert_eq!(read(&own).unwrap().samples, [1, 2, 3, 0]);
        assert!(read(b"GIF89a").is_err());
        assert!(read(&file([8, 0, 0, 0, 0], 2, 2, &[], &[0, 1, 2])).is_err());
    }

    /// spec 066 FR10: each filter is undone, and the passes of an interlaced picture go to their places.
    #[test]
    fn lines_are_put_together() {
        let lines =
            [&[0u8, 10, 20, 30][..], &[1, 1, 1, 1], &[2, 1, 1, 1], &[3, 1, 1, 1], &[4, 1, 1, 1]].concat();
        let own = read(&file([8, 0, 0, 0, 0], 3, 5, &[], &lines)).unwrap().bytes();
        let gray: Vec<u8> = own.as_chunks::<4>().0.iter().map(|p| p[0]).collect();
        // By hand: 1, 2, 3; 2, 3, 4; 1+2/2, 1+(2+3)/2, 1+(3+4)/2; and Paeth's guess for each.
        assert_eq!(gray, [10, 20, 30, 1, 2, 3, 2, 3, 4, 2, 3, 4, 3, 4, 5]);
        // Of 3 by 3 pixels the first pass has one, the fourth, fifth, sixth and seventh have the others.
        let lines = [&[0u8, 1][..], &[0, 2], &[0, 3, 4], &[0, 5], &[0, 6], &[0, 7, 8, 9]].concat();
        let own = read(&file([8, 0, 0, 0, 1], 3, 3, &[], &lines)).unwrap().bytes();
        let gray: Vec<u8> = own.as_chunks::<4>().0.iter().map(|p| p[0]).collect();
        assert_eq!(gray, [1, 5, 2, 7, 8, 9, 3, 6, 4]);
    }
}
