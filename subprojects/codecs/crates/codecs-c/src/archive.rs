//! The program of RFC 6716, which its Appendix A has as an archive in letters: lines that begin with `###`, in base64, of a `tar` that `gzip` has packed (§A.1).

use std::io::Read as _;

use anyhow::{Context as _, Result, bail, ensure};
use flate2::read::GzDecoder;

/// The archive that the appendix has.
pub fn of_appendix(rfc: &str) -> Result<Vec<u8>> {
    let letters: String = rfc.lines().filter_map(|line| line.strip_prefix("   ###")).map(str::trim).collect();
    ensure!(!letters.is_empty(), "the text has no archive");
    let mut packed = Vec::with_capacity(letters.len() / 4 * 3);
    for group in letters.as_bytes().chunks(4) {
        ensure!(group.len() == 4, "base64 that ends too early");
        let fill = group.iter().filter(|letter| **letter == b'=').count();
        let mut bits = 0;
        for letter in group {
            bits = bits << 6
                | match letter {
                    b'A'..=b'Z' => u32::from(letter - b'A'),
                    b'a'..=b'z' => u32::from(letter - b'a') + 26,
                    b'0'..=b'9' => u32::from(letter - b'0') + 52,
                    b'+' => 62,
                    b'/' => 63,
                    b'=' => 0,
                    _ => bail!("`{}` is not of base64", *letter as char),
                };
        }
        packed.extend_from_slice(&bits.to_be_bytes()[1..4 - fill]);
    }
    let mut out = Vec::new();
    GzDecoder::new(&packed[..]).read_to_end(&mut out).context("the archive of the appendix")?;
    Ok(out)
}

/// The files of a `tar` archive with their paths: blocks of 512 bytes, one with the name and the size of a file, and then those of the file.
pub fn files(tar: &[u8]) -> Result<Vec<(String, String)>> {
    let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).trim_matches(['\0', ' ']).to_string();
    let (mut all, mut at) = (Vec::new(), 0);
    while let Some(head) = tar.get(at..at + 512).filter(|head| head.iter().any(|byte| *byte != 0)) {
        let name = text(head[..100].split(|byte| *byte == 0).next().unwrap_or_default());
        let size = text(&head[124..136]);
        let size = usize::from_str_radix(&size, 8).with_context(|| format!("the size of {name}"))?;
        let own = tar.get(at + 512..at + 512 + size).with_context(|| format!("{name} has no end"))?;
        if matches!(head[156], b'0' | 0) {
            all.push((name, String::from_utf8_lossy(own).into_owned()));
        }
        at += 512 + size.next_multiple_of(512);
    }
    ensure!(!all.is_empty(), "an archive without files");
    Ok(all)
}

/// The paths of a list in a file for `make`: `NAME = a.c \` and so on, to the first line without `\`.
pub fn listed(list: &str, name: &str) -> Result<Vec<String>> {
    let begins = |line: &&str| line.split_once('=').is_some_and(|(own, _)| own.trim() == name);
    let mut all = Vec::new();
    for line in list.lines().skip_while(|line| !begins(line)) {
        let own = line.split_once('=').map_or(line, |(_, own)| own);
        all.extend(own.trim_end_matches('\\').split_whitespace().map(str::to_string));
        if !line.trim_end().ends_with('\\') {
            break;
        }
    }
    ensure!(!all.is_empty(), "no list `{name}`");
    Ok(all)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 068 FR11: the files of an archive, and the list of those that a program is made of.
    #[test]
    fn archives_have_files() {
        let mut tar = vec![0; 512];
        tar[..7].copy_from_slice(b"a/b.c\0\0");
        tar[124..136].copy_from_slice(b"00000000005\0");
        tar[156] = b'0';
        tar.extend_from_slice(b"int a");
        tar.resize(2048, 0);
        assert_eq!(files(&tar).unwrap(), [("a/b.c".to_string(), "int a".to_string())]);
        tar.truncate(514);
        assert!(files(&tar).is_err());
        let list = "X = z.c\nA_SOURCES = a/b.c \\\na/c.c\nB = d.c\n";
        assert_eq!(listed(list, "A_SOURCES").unwrap(), ["a/b.c", "a/c.c"]);
        assert!(listed(list, "C").is_err());
    }
}
