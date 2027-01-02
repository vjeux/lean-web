#![forbid(unsafe_code)]
//! Reads the text of PDFs (spec 004 FR25): their characters with their places, the lines, paragraphs and sections that these make, and
//! which of the sections the libraries have.

pub mod charts;
pub mod content;
mod corrections;
mod crypt;
pub mod document;
pub mod edits;
mod encryption;
pub use encryption::md5;
mod file;
mod filter;
pub mod font;
mod formulas;
pub mod lines;
pub mod names;
mod object;
mod signs;
pub mod structure;
pub mod tables;
pub mod units;

use std::path::{Path, PathBuf};

use ::units::{Counted, Said, Tree};
use anyhow::{Context as _, Result, ensure};

pub use document::Document;
pub use file::{File, Page};
pub use names::Names;
pub use object::{Dictionary, Object};
pub use structure::Tagged;

use crate::units::Text;

/// The units of the texts among these inputs that are PDFs, by what a tree has of them. The other inputs say what the names
/// of glyphs stand for, how wide those of the standard fonts are, and what is corrected: `x690-erratum` is an erratum to `x690`.
pub fn coverage(inputs: &[(String, PathBuf)], tree: &Tree) -> Result<Vec<Counted>> {
    const BESIDE: [&str; 4] = [names::GLYPHS, names::METRICS, names::ENCODINGS, corrections::INPUT];
    const ERRATUM: &str = "-erratum";
    let directory = |name: &str| {
        let found = inputs.iter().find(|(input, _)| input == name).map(|(_, directory)| directory);
        found.with_context(|| format!("no `--input {name}=…`, which it needs besides the texts"))
    };
    let names =
        Names::read(directory(names::GLYPHS)?, directory(names::METRICS)?, directory(names::ENCODINGS)?)?;
    let corrections = directory(corrections::INPUT)?;
    let texts: Vec<(Text, PathBuf)> = inputs
        .iter()
        .filter(|(name, _)| !BESIDE.contains(&name.as_str()) && !name.ends_with(ERRATUM))
        .map(|(name, directory)| parts(name, directory))
        .collect::<Result<Vec<_>>>()?
        .concat();
    let units = |(text, path): &(Text, PathBuf)| -> Result<Vec<Said>> {
        let document = read(path, &names)?;
        // The text is corrected, and not its addendum.
        let mut corrections =
            if text.part.is_empty() { corrections::read(corrections, &text.name)? } else { vec![] };
        if let Ok(directory) = directory(&format!("{}{ERRATUM}", text.name)) {
            for (_, path) in parts(&text.name, directory)? {
                corrections.push(corrections::of_an_erratum(&read(&path, &names)?, &document)?);
            }
        }
        Ok(units::units(text, &document, &corrections, tree))
    };
    // A long one takes a second.
    let threads = processors::share();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let mut found: Vec<(usize, Result<Vec<Said>>)> = std::thread::scope(|scope| {
        let work = || {
            let mut own = Vec::new();
            loop {
                let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                let Some(text) = texts.get(i) else { return own };
                own.push((i, units(text)));
            }
        };
        let workers: Vec<_> = (0..threads).map(|_| scope.spawn(work)).collect();
        workers.into_iter().flat_map(|worker| worker.join().expect("no thread panicked")).collect()
    });
    found.sort_by_key(|(i, _)| *i);
    let counted = |(i, units): (usize, Result<Vec<Said>>)| {
        let (text, path) = &texts[i];
        // By its path in the input, for it can be in an archive.
        let file = path.strip_prefix(directory(&text.name)?)?.to_string_lossy().into_owned();
        Ok(Counted { text: text.name.clone(), cited: text.cited.clone(), file, units: units? })
    };
    found.into_iter().map(counted).collect()
}

/// A document, of which every glyph has to be known.
fn read(path: &Path, names: &Names) -> Result<Document> {
    let bytes = std::fs::read(path).with_context(|| format!("reading {}", path.display()))?;
    let document = Document::read(bytes, names).with_context(|| format!("in {}", path.display()))?;
    ensure!(
        document.unknown.is_empty(),
        "{} has glyphs of which nobody knows the character. Look at them, and add them to `glyphs.txt`: {:?}",
        path.display(),
        document.unknown
    );
    ensure!(
        document.unread.is_empty(),
        "{} draws strokes among letters that no line has, by page and place: {:?}. Read the sign that they are in `lines`.",
        path.display(),
        document.unread
    );
    ensure!(!document.sections.is_empty(), "{} has no sections", path.display());
    let missing = &document.missing;
    ensure!(missing.is_empty(), "{}: its contents have what the text has not: {missing:?}", path.display());
    let over = &document.passed_over;
    ensure!(
        over.is_empty(),
        "{}: lines that begin as headings do, by page, whose numbers follow none: {over:?}",
        path.display()
    );
    Ok(document)
}

/// The one PDF of an input that came in archives, of which one has it.
pub fn in_archives(name: &str, directory: &Path) -> Result<PathBuf> {
    let mut found = Vec::new();
    for archive in inside(directory)?.iter().filter(|path| path.is_dir()) {
        found.extend(inside(archive)?.into_iter().filter(|path| is_pdf(path)));
    }
    ensure!(found.len() == 1, "{name} has {} PDFs in its archives", found.len());
    Ok(found.remove(0))
}

fn inside(directory: &Path) -> Result<Vec<PathBuf>> {
    std::fs::read_dir(directory)
        .with_context(|| format!("reading {}", directory.display()))?
        .map(|entry| Ok(entry?.path()))
        .collect()
}

fn is_pdf(path: &Path) -> bool {
    path.extension().is_some_and(|extension| extension == "pdf")
}

/// The PDFs of an input, with how each is cited: those in its directory, or, where it has none, those in the archives that it came in.
fn parts(name: &str, directory: &Path) -> Result<Vec<(Text, PathBuf)>> {
    let mut files: Vec<PathBuf> = inside(directory)?.into_iter().filter(|path| is_pdf(path)).collect();
    if name == GLES {
        return texts_of_gles(directory);
    }
    if files.is_empty() {
        let text = Text { name: name.to_string(), cited: name.to_string(), part: String::new() };
        return Ok(vec![(text, in_archives(name, directory)?)]);
    }
    files.sort();
    // Where the text has several with numbers of their own, as Adobe's notes #5176 and #5177, these stand in front of the names of its units.
    let has_numbers = files.len() > 1;
    let of = |path: PathBuf| {
        let stem = path.file_stem().unwrap_or_default().to_string_lossy().into_owned();
        let (cited, part) = match stem.as_str() {
            "addendum" => (format!("{name}-add"), "Addendum, ".to_string()),
            _ if has_numbers && stem.bytes().all(|byte| byte.is_ascii_digit()) => {
                (format!("{name}-{stem}"), format!("{stem}, "))
            }
            _ => match (stem.strip_prefix("part"), stem.strip_prefix(&format!("{name}-"))) {
                (Some(number), _) => (format!("{name}-{number}"), format!("Part {number}, ")),
                (_, Some(version)) => (stem.clone(), format!("Version {version}, ")),
                _ => (name.to_string(), String::new()),
            },
        };
        (Text { name: name.to_string(), cited, part }, path)
    };
    Ok(files.into_iter().map(of).collect())
}

/// The input with four texts of the Khronos Group, which lie in directories by their versions: two of OpenGL ES, and two of its shading language.
const GLES: &str = "khronos-gles";

/// Those texts, each by the name that comments have for it: `GLSL ES 1.00, §4.5.2`.
fn texts_of_gles(directory: &Path) -> Result<Vec<(Text, PathBuf)>> {
    let of = |(file, name, cited): (&str, &str, &str)| {
        let path = directory.join("specs/es").join(file);
        ensure!(path.is_file(), "{GLES} has no {file}");
        Ok((Text { name: GLES.to_string(), cited: cited.to_string(), part: format!("{name}, ") }, path))
    };
    let files = [
        ("2.0/es_full_spec_2.0.pdf", "OpenGL ES 2.0", "opengl-es-2.0"),
        ("2.0/GLSL_ES_Specification_1.00.pdf", "GLSL ES 1.00", "glsl-es-1.00"),
        ("3.0/es_spec_3.0.pdf", "OpenGL ES 3.0", "opengl-es-3.0"),
        ("3.0/GLSL_ES_Specification_3.00.pdf", "GLSL ES 3.00", "glsl-es-3.00"),
    ];
    files.into_iter().map(of).collect()
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use versions::{DEFAULT_SET, Versions};

    use super::*;

    /// The document of a pinned text, or nothing where its files are not here.
    fn pinned(name: &str, file: &str) -> Option<Document> {
        let versions = Versions::load(&Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")).unwrap();
        let set = versions.set(DEFAULT_SET).unwrap();
        let directory = |name: &str| set.if_there(name).unwrap();
        let [glyphs, metrics, encodings] = [names::GLYPHS, names::METRICS, names::ENCODINGS].map(directory);
        let names = Names::read(&glyphs?, &metrics?, &encodings?).unwrap();
        Some(read(&directory(name)?.join(file), &names).unwrap())
    }

    fn text(document: &Document, section: &str) -> String {
        let section = document.section(section).unwrap_or_else(|| panic!("no section {section}"));
        section.blocks.iter().map(document::Block::text).collect::<Vec<_>>().join("\n")
    }

    /// spec 004 FR25: lines of the pinned standards, as they stand on the pages. Each has something that one program writes
    /// in its own way: scripts, accents, fractions, sums, brackets drawn in pieces, letters without a map, or with a wrong one.
    #[test]
    fn lines_of_pinned_texts() {
        let lines = [
            ("fips203", "fips203.pdf", "4.3", "5:   zeta ← ζ^{BitRev_7(i)} mod q"),
            (
                "fips203",
                "fips203.pdf",
                "4.3",
                "Output: array f̂ ∈ ℤ_q^{256}.   ▷ the coefficients of the NTT of the input polynomial",
            ),
            ("fips203", "fips203.pdf", "4.2.1", "x ⟼ ⌈(2^d/q) ⋅ x⌋ mod 2^d ."),
            (
                "fips204",
                "fips204.pdf",
                "6.2",
                "26:   h ← MakeHint(−⟨⟨ct_0⟩⟩, w − ⟨⟨cs_2⟩⟩ + ⟨⟨ct_0⟩⟩)   ▷ Signer’s hint",
            ),
            (
                "fips186-5",
                "fips186-5.pdf",
                "5.4.1",
                "is 8 × (emLen − ℎLen − 1), where “emLen – hLen – 1” is the output length in bytes of the",
            ),
            (
                "fips186-5",
                "fips186-5.pdf",
                "C.1",
                "k-bit integers. Following Pomerance et al., p_{k,t} can be (over) estimated by the ratio of the",
            ),
            (
                "fips197",
                "fips197.pdf",
                "4",
                "In order to define addition and multiplication in GF(2^8), each byte {b_7 b_6 b_5 b_4 b_3 b_2 b_1 b_0} is",
            ),
            ("sp800-38d", "sp800-38d.pdf", "6.5", "2. Let n = ⌈len(X )/128⌉."),
            ("sec1", "sec1.pdf", "2.3.8", "x = ∑_{i=0}^{mlen−1} 2^{8(mlen−1−i)}M_i."),
            ("sec1", "sec1.pdf", "3.1.1.2.1", "6. Check that h ≤ 2^{t/8}, and that h = ⌊(√p + 1)^2/n⌋."),
            ("fips186-5", "fips186-5.pdf", "C.1", "1.1 For M = 3, 4 …⌊2√(k − 1) − 1⌋   (1)"),
            ("sec2", "sec2-1.0.pdf", "2.1", "cofactor h = #E(𝔽_p)/n."),
            ("sp800-38c", "sp800-38c.pdf", "C.4", "B:   71101112 13141516 1718191a 1b1c0020   07-20-2007:"),
            ("fips203", "fips203.pdf", "5.1", "Algorithm 13 K-PKE.KeyGen(d)"),
            ("fips197", "fips197.pdf", "4.2", "XTIMES(b) = {   (4.5)"),
            (
                "fips180-4",
                "fips180-4.pdf",
                "4.2.1",
                "SHA-1 uses a sequence of eighty constant 32-bit words, K_0, K_1,…, K_{79}, which are given by",
            ),
            (
                "fips180-4",
                "fips180-4.pdf",
                "5.1.1",
                "ℓ +1+ k ≡ 448mod512. Then append the 64-bit block that is equal to the number ℓ expressed",
            ),
            ("fips180-4", "fips180-4.pdf", "6.1.2", "H_0^{(N)} ‖H_1^{(N)} ‖H_2^{(N)} ‖H_3^{(N)} ‖H_4^{(N)}"),
            ("sp800-186", "sp800-186.pdf", "3.3.1.5", "tr:   −148380926981691413899619140297051490364542\\"),
            (
                "fips205",
                "fips205.pdf",
                "5.2",
                "7: msg ← msg ∥ base_2^b (toByte (csum, ⌈(len_2⋅lg_w)/8⌉) , lg_w, len_2)   ▷ convert to base w",
            ),
            ("sp800-38a", "addendum.pdf", "2", "5.   Let P_n^*=C_{n-1}^* ⊕ Z^*."),
            // Roots whose sign is drawn, lines over letters, and what is small above or below, as these texts write them.
            (
                "fips186-5",
                "fips186-5.pdf",
                "A.1.1",
                "(√2 )(2^{(nlen / 2) – 1}) ≤ p ≤ (2^{nlen / 2}– 1), where nlen is the appropriate length for the",
            ),
            (
                "fips186-4",
                "fips186-4.pdf",
                "C.7",
                "1. Prepare a table of primes less than √c . This can be done by applying the sieve procedure in",
            ),
            ("fips186-4", "fips186-4.pdf", "F.1", "1.1 For M = 3, 4 … ⌊2√(k −1) −1⌋   (1)"),
            (
                "fips203",
                "fips203.pdf",
                "7.1",
                "2. (Encapsulation key check) Check e̅k̅ as specified in Section 7.2.",
            ),
            ("sec1", "sec1.pdf", "3.4", "Q̄_{2,U} = x̄ + 2^{⌈(log_2 n)/2⌉}."),
            ("fips203", "fips203.pdf", "7.1", "1: d ←^$− B^{32}   ▷ d is 32 random bytes (see Section 3.3)"),
            ("fips203", "fips203.pdf", "7.1", "2: z ←^$− B^{32}   ▷ z is 32 random bytes (see Section 3.3)"),
            (
                "fips186-5",
                "fips186-5.pdf",
                "B.3.3",
                "symbol (D/C) = −1 and GCD (C, (1−D)/4) = 1. See Appendix B.5 for an approved method",
            ),
            ("fips186-4", "fips186-4.pdf", "C.3", "Error probability = 2^{−80}"),
            (
                "fips203",
                "fips203.pdf",
                "2.4.2",
                "∑_{i←1}^n(i + 3)) will be used for simple summations instead of a “for” loop.",
            ),
            ("sp800-186", "sp800-186.pdf", "D.2.1", "Output: Compressed point P̲"),
        ];
        // Each document is read once, and beside the others.
        let files: BTreeSet<(&str, &str)> = lines.iter().map(|(name, file, ..)| (*name, *file)).collect();
        processors::in_parallel(&files.into_iter().collect::<Vec<_>>(), |(name, file)| {
            let Some(document) = pinned(name, file) else { return };
            for (_, _, section, line) in lines.iter().filter(|(_, own, ..)| own == file) {
                let text = text(&document, section);
                assert!(
                    text.lines().any(|own| own.trim() == *line),
                    "{file}, {section} has no line `{line}`:\n{text}"
                );
            }
        });
    }

    /// spec 004 FR25: how many of each sign, and of each script, sections of SM3 and SM4 have on their pages. SM3 draws its signs as
    /// pictures, and the map of SM4 leaves out most of the small digits. These texts are cited by their numbers alone (spec 003 FR14).
    #[test]
    fn signs_of_pinned_texts() {
        for (name, section, signs) in [
            ("sm3", "4.3", &[("⊕", 4), ("∧", 5), ("∨", 3), ("¬", 1), ("≤", 8)][..]),
            ("sm3", "4.4", &[("⊕", 4), ("<", 12)]),
            ("sm3", "5.2", &[("≡", 1)]),
            ("sm4", "5", &[("_0", 4), ("_1", 4), ("_2", 2), ("_3", 2), ("_{31}", 2), ("_i", 4)]),
            ("sm4", "6.1", &[("⊕", 4), ("∈", 2)]),
        ] {
            let Some(document) = pinned(name, &format!("{name}.pdf")) else { continue };
            let text = text(&document, section);
            for (sign, count) in signs {
                assert_eq!(text.matches(sign).count(), *count, "{sign} in {name}, {section}");
            }
        }
    }

    /// spec 004 FR25: every algorithm with a number is there, and what NIST corrects.
    #[test]
    fn nothing_with_a_number_is_lost() {
        for (name, count) in
            [("fips203", 21), ("fips204", 49), ("fips205", 25), ("sp800-38d", 5), ("sp800-38f", 10)]
        {
            let Some(document) = pinned(name, &format!("{name}.pdf")) else { continue };
            let lines =
                document.sections.iter().flat_map(|section| &section.blocks).flat_map(|block| &block.lines);
            let found: Vec<String> =
                lines.filter_map(|placed| Some(document::part(&placed.line.text())?.to_string())).collect();
            let expected: Vec<String> = (1..=count).map(|number| number.to_string()).collect();
            assert_eq!(found, expected, "{name}");
        }
        let versions = Versions::load(&Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")).unwrap();
        let set = versions.set(DEFAULT_SET).unwrap();
        let Some(directory) = set.if_there(corrections::INPUT).unwrap() else { return };
        let count = |name: &str| corrections::read(&directory, name).unwrap().len();
        assert_eq!(["fips186-5", "fips203", "fips204", "sp800-186", "fips205"].map(count), [4, 2, 12, 2, 0]);
    }
}
