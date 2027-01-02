//! The texts that are PDFs, each with how it is read.

use std::path::Path;

use anyhow::{Context as _, Result, bail};
use pdf_text::names::{ENCODINGS, GLYPHS, METRICS};
use pdf_text::{Document, Names, Tagged};
use versions::VersionSet;

use crate::markdown::Section;
use crate::printed::Headings;
use crate::tagged::Scripts;
use crate::{amendments, placed, printed, tagged};

/// How the sections of a file are found.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum How {
    /// The file says them itself.
    Tagged,
    /// The same, with every subscript told from the letters before it: for the reader of H.264, which has to know whether `d00` is a name.
    Scripted,
    /// By their headings, whose letters are other ones.
    Printed,
    /// By their numbers alone.
    Numbered,
    /// By their headings, and every block by the places of its lines: VP9's text.
    Placed,
    /// By their numbers in a text whose pages are pictures.
    Scanned,
}

impl How {
    pub fn of(word: &str) -> Result<How> {
        Ok(match word {
            "tagged" => How::Tagged,
            "scripted" => How::Scripted,
            "printed" => How::Printed,
            "numbered" => How::Numbered,
            "scanned" => How::Scanned,
            "placed" => How::Placed,
            _ => bail!("a file is `tagged`, `printed`, `numbered` or `scanned`, and not `{word}`"),
        })
    }
}

pub struct Text {
    /// Its name in `external.toml`.
    pub name: &'static str,
    /// The one by which comments cite it: `h222.0` for `H.222.0`, whose input is called `h222-0`.
    pub cited: &'static str,
    /// Its files, the text itself first and then its corrigenda.
    pub files: &'static [&'static str],
    how: How,
}

/// A text that comments cite by the name of its input.
const fn text(name: &'static str, files: &'static [&'static str], how: How) -> Text {
    Text { name, cited: name, files, how }
}

pub const TEXTS: &[Text] = &[
    text("h264", &["h264.pdf"], How::Tagged),
    text("h265", &["h265.pdf"], How::Tagged),
    Text { cited: "h222.0", ..text("h222-0", &["h222-0.pdf"], How::Tagged) },
    text("g711", &["g711.pdf"], How::Printed),
    text("ebu-tech-3306", &["tech3306v1_1.pdf"], How::Printed),
    text("h273", &["h273.pdf"], How::Tagged),
    text("bt601", &["bt601.pdf"], How::Tagged),
    text("bt709", &["bt709.pdf"], How::Tagged),
    text("bt2020", &["bt2020.pdf"], How::Printed),
    text("bt2100", &["bt2100.pdf"], How::Tagged),
    text("icc", &["icc.pdf"], How::Printed),
    text("icc-v2", &["icc.pdf"], How::Printed),
    text("iso14496-12", &["iso14496-12.pdf"], How::Tagged),
    text("iso14496-14", &["iso14496-14.pdf"], How::Tagged),
    text("iso14496-15", &["iso14496-15.pdf"], How::Tagged),
    text("iso14496-1", &["iso14496-1.pdf"], How::Tagged),
    text("iso23001-7", &["iso23001-7.pdf"], How::Tagged),
    text("iso14496-3", &["iso14496-3.pdf"], How::Numbered),
    text("iso14496-26", &["iso14496-26.pdf"], How::Tagged),
    text("iso13818-7", &["iso13818-7.pdf", "corrigendum-1.pdf", "corrigendum-2.pdf"], How::Printed),
    text("iso11172-3", &["iso11172-3.pdf", "corrigendum-1.pdf"], How::Scanned),
    text("iso13818-3", &["iso13818-3.pdf"], How::Numbered),
    text("iso23008-12", &["iso23008-12.pdf", "amendment-1.pdf", "amendment-2.pdf"], How::Tagged),
    text("iso23000-22", &["iso23000-22.pdf"], How::Tagged),
    text("iso21496-1", &["iso21496-1.pdf"], How::Tagged),
    text("cipa-dc-008", &["cipa-dc-008.pdf"], How::Printed),
    text("iso18181-1", &["iso18181-1.pdf"], How::Tagged),
    text("iso18181-2", &["iso18181-2.pdf"], How::Tagged),
    text("iso18181-3", &["iso18181-3.pdf"], How::Tagged),
];

/// What the names of glyphs stand for.
pub fn names(set: &VersionSet) -> Result<Names> {
    Names::read(&set.directory(GLYPHS)?, &set.directory(METRICS)?, &set.directory(ENCODINGS)?)
}

impl Text {
    /// The sections of all of its files. A corrigendum is one section: what it changes is named in it by the numbers of the text. An amendment, which is longer, is cut
    /// by these numbers (`amendments`).
    pub fn sections(&self, directory: &Path, names: &Names) -> Result<Vec<Section>> {
        let mut all = Vec::new();
        for (at, file) in self.files.iter().enumerate() {
            let is_amendment = file.starts_with("amendment-");
            let how = if at == 0 || is_amendment { self.how } else { How::Printed };
            let own = read(&directory.join(file), file, how, names)?;
            if at == 0 {
                all.extend(own);
                continue;
            }
            if is_amendment {
                all.extend(amendments::sections(own, at));
                continue;
            }
            let title = file.trim_end_matches(".pdf").to_string();
            let blocks = own.into_iter().flat_map(|section| section.blocks).collect();
            all.push(Section { number: String::new(), title, file, blocks });
        }
        Ok(all)
    }
}

/// The sections of a file.
pub fn read(path: &Path, file: &'static str, how: How, names: &Names) -> Result<Vec<Section>> {
    let bytes = std::fs::read(path).with_context(|| format!("reading {}", path.display()))?;
    let own = match how {
        How::Tagged => Tagged::read(bytes, names).and_then(|own| tagged::sections(&own, file, Scripts::Far)),
        How::Scripted => {
            Tagged::read(bytes, names).and_then(|own| tagged::sections(&own, file, Scripts::All))
        }
        How::Printed => {
            Document::read(bytes, names).and_then(|own| printed::sections(&own, file, Headings::Letters))
        }
        How::Numbered => {
            Document::read(bytes, names).and_then(|own| printed::sections(&own, file, Headings::Numbers))
        }
        How::Placed => Document::read(bytes, names).and_then(|own| placed::sections(&own, file)),
        How::Scanned => Document::read_scanned(bytes, names)
            .and_then(|own| printed::sections(&own, file, Headings::Misread)),
    };
    own.with_context(|| path.display().to_string())
}
