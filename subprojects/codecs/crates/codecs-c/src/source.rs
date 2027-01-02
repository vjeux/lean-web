//! The programs as their RFCs print them: files in blocks of code, or an archive in letters.

use std::collections::BTreeMap;

use anyhow::{Context as _, Result, ensure};

use crate::archive;
use crate::patches;
use crate::tokens::Files;

/// Files that the programs include and that the RFCs have not.
const GIVEN: [(&str, &str); 5] = [
    ("c.h", include_str!("given/c.h")),
    ("math.h", include_str!("given/math.h")),
    ("opus_build.h", include_str!("given/opus_build.h")),
    ("vpx_codec.h", include_str!("given/vpx_codec.h")),
    ("vpx_config.h", ""),
];

/// The program that the tests of the machine run.
const OWN: &str = include_str!("given/own.c");

/// The files of C's own library. What is used of them is in `c.h`.
const OF_C: [&str; 12] = [
    "assert.h",
    "float.h",
    "inttypes.h",
    "limits.h",
    "malloc.h",
    "setjmp.h",
    "stdarg.h",
    "stddef.h",
    "stdint.h",
    "stdio.h",
    "stdlib.h",
    "string.h",
];

/// A program: its files, and the section that each stands in.
#[derive(Default)]
pub struct Program {
    /// How comments name its text: `RFC 6386`.
    pub name: &'static str,
    pub files: Files,
    pub sections: BTreeMap<String, String>,
    /// A file that is read before each of them, or none.
    pub before: &'static str,
    /// What is called from outside. Only these and what they need are made; without any, all of it.
    pub roots: &'static [&'static str],
}

/// What is called of the program of Opus: its decoder, its range encoder, and what says of a packet what is in it.
const OF_OPUS: [&str; 24] = [
    "ec_enc_bit_logp",
    "ec_enc_bits",
    "ec_enc_done",
    "ec_enc_icdf",
    "ec_enc_init",
    "ec_enc_patch_initial_bits",
    "ec_enc_shrink",
    "ec_enc_uint",
    "ec_encode",
    "ec_encode_bin",
    "ec_tell_frac",
    "opus_decode",
    "opus_decode_float",
    "opus_decoder_ctl",
    "opus_decoder_get_nb_samples",
    "opus_decoder_get_size",
    "opus_decoder_init",
    "opus_multistream_decode",
    "opus_multistream_decode_float",
    "opus_multistream_decoder_ctl",
    "opus_multistream_decoder_get_size",
    "opus_multistream_decoder_init",
    "opus_packet_get_nb_frames",
    "opus_packet_parse",
];

impl Program {
    /// The decoder of RFC 6386, §20, from its text without pages (`rfc_text::corrections::text`).
    pub fn rfc6386(rfc: &str) -> Result<Program> {
        let mut own = Program { name: "RFC 6386", ..Program::default() };
        for (section, name, text) in files(rfc)? {
            own.sections.insert(name.clone(), format!("§{section}"));
            ensure!(own.files.insert(name.clone(), text).is_none(), "two files are called {name}");
        }
        Ok(own.with_what_is_given())
    }

    /// The program of RFC 6716, Appendix A, with the changes of RFC 8251, §3 to §9: the files that its own lists name for computing with a `float`, and
    /// the headers.
    pub fn rfc6716(rfc: &str, changes: &str) -> Result<Program> {
        let mut own =
            Program { name: "RFC 6716", before: "opus_build.h", roots: &OF_OPUS, ..Program::default() };
        for (path, text) in opus_files(rfc, changes)?.0 {
            let name = path.rsplit('/').next().unwrap_or(&path).to_string();
            own.sections.insert(name.clone(), "§A".to_string());
            ensure!(own.files.insert(name.clone(), text).is_none(), "two files are called {name}");
        }
        Ok(own.with_what_is_given())
    }

    /// A program of our own.
    pub fn own() -> Program {
        let files = [("own.c".to_string(), OWN.to_string())].into();
        let sections = [("own.c".to_string(), "of `codecs-c`".to_string())].into();
        Program { name: "a test", files, sections, ..Program::default() }.with_what_is_given()
    }

    fn with_what_is_given(mut self) -> Program {
        self.files.extend(GIVEN.map(|(name, text)| (name.to_string(), text.to_string())));
        self.files.extend(OF_C.map(|name| (name.to_string(), "#include \"c.h\"\n".to_string())));
        self
    }
}

/// The files of a program with their paths, and which of them are compiled.
pub type WithPaths = (Vec<(String, String)>, Vec<String>);

/// The files of the program of RFC 6716 with the changes of RFC 8251, by their paths in its archive: those that its own lists name for computing with a `float`, and the headers. The second
/// part is these lists.
pub fn opus_files(rfc: &str, changes: &str) -> Result<WithPaths> {
    let all = archive::files(&archive::of_appendix(rfc)?)?;
    let mut sources = Vec::new();
    for (list, name) in [
        ("celt", "CELT_SOURCES"),
        ("silk", "SILK_SOURCES"),
        ("silk", "SILK_SOURCES_FLOAT"),
        ("opus", "OPUS_SOURCES"),
    ] {
        let list = format!("{list}_sources.mk");
        let list = all.iter().find(|(path, _)| path.ends_with(&list)).context("a list of sources")?;
        sources.extend(archive::listed(&list.1, name)?);
    }
    let mut changes = patches::read(changes)?;
    let mut files = Vec::new();
    for (path, text) in all {
        // Without the directory of the archive itself.
        let path = path.split_once('/').map_or(&*path, |(_, path)| path).to_string();
        if path.ends_with(".h") || sources.contains(&path) {
            let text = patches::apply(&mut changes, &path, text)?;
            files.push((path, text));
        }
    }
    ensure!(changes.is_empty(), "changes of files that are not there");
    Ok((files, sources))
}

/// The files of an RFC that has each of them in a section of its own, called by its name: `20.2.  bool_decoder.h`.
fn files(rfc: &str) -> Result<Vec<(String, String, String)>> {
    let lines: Vec<&str> = rfc.lines().collect();
    let mut all = Vec::new();
    let mut title: Option<(String, String)> = None;
    let mut at = 0;
    while at < lines.len() {
        let line = lines[at];
        if let Some((number, name)) = line.split_once(".  ")
            && number.chars().all(|c| c.is_ascii_digit() || c == '.')
            && !number.is_empty()
        {
            title = (name.ends_with(".h") || name.ends_with(".c"))
                .then(|| (number.to_string(), name.to_string()));
        }
        at += 1;
        let (true, Some((number, name))) = (line.starts_with("   ---- Begin code block"), &title) else {
            continue;
        };
        let end = lines[at..].iter().position(|line| line.starts_with("   ---- End code block"));
        let end = at + end.with_context(|| format!("{name} has no end"))?;
        let mut own = String::new();
        for line in &lines[at..end] {
            // Where a page ends in a line that goes on, an empty one is left.
            if !(line.is_empty() && own.ends_with("\\\n")) {
                own += line.strip_prefix("   ").unwrap_or(line.trim_start());
                own.push('\n');
            }
        }
        all.push((number.clone(), name.clone(), own));
        (title, at) = (None, end);
    }
    ensure!(!all.is_empty(), "no files");
    Ok(all)
}

#[cfg(test)]
mod tests {
    use super::*;

    const RFC: &str = "1.  Title\n\n2.1.  a.h\n\n   ---- Begin code block ---\n\n   int a = \\\n\n     3;\n   int b;\n\n   int c;\n\
        \x20  ---- End code block ---\n\n2.2.  Other\n\n   ---- Begin code block ---\n   x\n   ---- End code block ---\n";

    /// spec 068 FR8: a file is what stands in the block of its section.
    #[test]
    fn files_stand_in_their_sections() {
        let all = files(RFC).unwrap();
        assert_eq!(
            all,
            [("2.1".to_string(), "a.h".to_string(), "\nint a = \\\n  3;\nint b;\n\nint c;\n".to_string())]
        );
        assert!(files("1.  Title\n").is_err());
    }
}
