//! The files of an input. Each is read, or listed with why it is not: nothing is left out in silence (spec 063 FR6).

use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result, bail, ensure};
use conformance::Cause;

/// What becomes of a file.
pub enum Use<R> {
    /// It has cases, which this reads.
    Read(R),
    /// It is left out, for this reason, by what is named: a decision, or `NO_TEST`. Without a name it is not there yet.
    LeftOut(&'static str, Option<&'static str>),
}

/// A file of an input that is read.
pub struct Found<R> {
    pub path: PathBuf,
    /// Its path in the input, with `/` between the names.
    pub name: String,
    pub reader: R,
}

/// The files of an input, by what becomes of them.
pub struct Sorted<R> {
    pub read: Vec<Found<R>>,
    pub left_out: Vec<(String, Cause)>,
}

/// Every file below a directory, sorted by `what`. A file of which `what` says nothing is an error.
pub fn sort<R>(root: &Path, what: impl Fn(&str) -> Option<Use<R>>) -> Result<Sorted<R>> {
    let mut sorted = Sorted { read: Vec::new(), left_out: Vec::new() };
    for (name, path) in below(root)? {
        match what(&name) {
            Some(Use::Read(reader)) => sorted.read.push(Found { path, name, reader }),
            Some(Use::LeftOut(why, by)) => sorted.left_out.push((name, Cause::left_out(why, by))),
            None => bail!("{name} is neither read nor on the list of what is left out"),
        }
    }
    Ok(sorted)
}

/// The octets of a text in base64, as hexadecimal digits (RFC 4648, 4). Its lines can end anywhere.
pub fn base64(written: &str) -> Result<String> {
    let mut out = String::new();
    let (mut bits, mut count) = (0u32, 0);
    for c in written.bytes().filter(|c| *c != b'=' && !c.is_ascii_whitespace()) {
        let value = match c {
            b'A'..=b'Z' => c - b'A',
            b'a'..=b'z' => c - b'a' + 26,
            b'0'..=b'9' => c - b'0' + 52,
            b'+' => 62,
            b'/' => 63,
            _ => bail!("a character that is not of base64"),
        };
        (bits, count) = (bits << 6 | u32::from(value), count + 6);
        if count >= 8 {
            count -= 8;
            for half in [bits >> (count + 4), bits >> count] {
                out.extend(char::from_digit(half & 0xf, 16));
            }
        }
    }
    Ok(out)
}

/// The octets of the first block of a file in PEM, as hexadecimal digits (RFC 7468, 3).
pub fn pem(text: &str) -> Result<String> {
    let mut lines = text.lines().skip_while(|line| !line.starts_with("-----BEGIN ")).skip(1);
    let written: String = lines.by_ref().take_while(|line| !line.starts_with("-----END ")).collect();
    let out = base64(&written)?;
    ensure!(!out.is_empty(), "no block of PEM");
    Ok(out)
}

/// The octets of a file, as digits.
pub fn hex(path: &Path) -> Result<String> {
    let own = std::fs::read(path).with_context(|| format!("reading {}", path.display()))?;
    Ok(own.iter().map(|b| format!("{b:02x}")).collect())
}

/// The files below a directory with their paths from it, in order.
pub fn below(root: &Path) -> Result<Vec<(String, PathBuf)>> {
    let mut found = Vec::new();
    let mut directories = vec![(String::new(), root.to_path_buf())];
    while let Some((prefix, directory)) = directories.pop() {
        let entries =
            std::fs::read_dir(&directory).with_context(|| format!("reading {}", directory.display()))?;
        for entry in entries {
            let entry = entry?;
            let name = entry.file_name().into_string().ok().context("a file name that is no text")?;
            let name = format!("{prefix}{name}");
            match entry.file_type()?.is_dir() {
                true => directories.push((format!("{name}/"), entry.path())),
                false => found.push((name, entry.path())),
            }
        }
    }
    found.sort();
    Ok(found)
}

#[cfg(test)]
mod tests {
    use conformance::NO_TEST;

    use super::*;

    /// spec 063 FR6: a file of a suite that nobody reads needs a reason, and one that nobody knows is an error.
    #[test]
    fn every_file_of_a_suite_is_read_or_listed() {
        let root = std::env::temp_dir().join(format!("crypto-vectors-files-{}", std::process::id()));
        std::fs::create_dir_all(root.join("aes/new")).unwrap();
        for name in ["aes/new/CBC.rsp", "aes/readme.txt", "sha.rsp"] {
            std::fs::write(root.join(name), "").unwrap();
        }
        let what = |name: &str| match name {
            _ if name.ends_with(".rsp") => Some(Use::Read(name.len())),
            "aes/readme.txt" => Some(Use::LeftOut("it is no vector", Some(NO_TEST))),
            _ => None,
        };
        let sorted = sort(&root, what).unwrap();
        let read: Vec<_> = sorted.read.iter().map(|file| (file.name.as_str(), file.reader)).collect();
        assert_eq!(read, [("aes/new/CBC.rsp", 15), ("sha.rsp", 7)]);
        let left_out = Cause::left_out("it is no vector", Some("no test"));
        assert_eq!(sorted.left_out, [("aes/readme.txt".to_string(), left_out)]);
        std::fs::write(root.join("aes/more.txt"), "").unwrap();
        let why = sort(&root, what).err().unwrap().to_string();
        std::fs::remove_dir_all(&root).unwrap();
        assert!(why.starts_with("aes/more.txt is neither read"), "{why}");
    }
}
