//! The C between the sentences of an RFC that has its program at the end (spec 068 FR8, DEC-7): RFC 6386 shows most of its algorithms in the sections before §20, too.
//!
//! What a block of code defines is read like the program, a file for each section, and becomes Lean in a namespace of its own. A block that only shows some
//! statements gets the head and the end of a function around it, which are ours. So all of it runs, and a test compares it with what the program has for it.
//! Figures and formulas stay in the text, each as one paragraph, for a mark to say what does them.

use std::collections::BTreeMap;

use anyhow::{Result, ensure};

use crate::source::Program;
use crate::tokens::Files;

/// What the definitions speak of without defining it, and what the functions around the statements need.
const GIVEN: &str = include_str!("given/narrative.h");
const GIVEN_BEHIND: &str = include_str!("given/statements.h");

/// Some statements of a block: all of it, or what stands behind its definitions, by how the first line begins.
struct Shown {
    section: &'static str,
    block: usize,
    begins: &'static str,
    head: &'static str,
    end: &'static str,
}

impl Shown {
    const fn new(
        section: &'static str,
        block: usize,
        begins: &'static str,
        head: &'static str,
        end: &'static str,
    ) -> Shown {
        Shown { section, block, begins, head, end }
    }
}

const SHOWN: [Shown; 18] = [
    Shown::new(
        "8.2",
        1,
        "Ymode = ",
        "int read_ymode(bool_decoder *d) { intra_mbmode Ymode;",
        "return Ymode; }",
    ),
    Shown::new("9.1", 2, "", "int start_code(PBI *pbi) {", "return 0; }"),
    Shown::new("9.1", 3, "", "void size_of_frame(PC *pc, unsigned char *c) {", "}"),
    Shown::new("9.6", 1, "", "void quant_indices(bool_decoder *d) {", "}"),
    Shown::new(
        "11.2",
        2,
        "Ymode = ",
        "int read_kf_ymode(bool_decoder *d) { intra_mbmode Ymode;",
        "return Ymode; }",
    ),
    Shown::new(
        "11.3",
        2,
        "",
        "int read_kf_bmode(bool_decoder *d, int A, int L) { intra_bmode Bmode;",
        "return Bmode; }",
    ),
    Shown::new(
        "11.4",
        2,
        "uv_mode = ",
        "int read_kf_uv_mode(bool_decoder *d) { intra_mbmode uv_mode;",
        "return uv_mode; }",
    ),
    Shown::new("13.2", 3, "", "int with_sign(bool_decoder *d, int v) {", "return v; }"),
    Shown::new("13.4", 1, "", "void update_coeff_probs(bool_decoder *d) {", "}"),
    Shown::new(
        "15.4",
        1,
        "",
        "void edge_limits(int loop_filter_level, int interior_limit, uint8 *to) {",
        "to[0] = mbedge_limit; to[1] = sub_bedge_limit; }",
    ),
    Shown::new(
        "15.4",
        2,
        "",
        "int interior_limit_of(int loop_filter_level, int sharpness_level) {",
        "return interior_limit; }",
    ),
    Shown::new(
        "15.4",
        3,
        "",
        "int hev_threshold_of(int we_are_decoding_akey_frame, int loop_filter_level) {",
        "return hev_threshold; }",
    ),
    Shown::new(
        "16.3",
        6,
        "",
        "int read_mv_ref(bool_decoder *d, const Prob *mv_ref_p) { mv_ref mvr;",
        "return mvr; }",
    ),
    Shown::new(
        "16.4",
        2,
        "part = ",
        "int read_partition(bool_decoder *d) { MVpartition part;",
        "return part; }",
    ),
    Shown::new(
        "16.4",
        3,
        "    sub_ref = ",
        "int read_sub_mv_ref(bool_decoder *d, int context) { sub_mv_ref sub_ref;",
        "return sub_ref; }",
    ),
    Shown::new("18.1", 2, "", "void whole_pixels(int x, int y, int *to) {", "to[0] = x; to[1] = y; }"),
    Shown::new(
        "19.1",
        1,
        "",
        "void frame_tag(PBI *pbi, int *to) { int key_frame, version, show_frame, first_part_size;",
        "to[0] = key_frame; to[1] = version; to[2] = show_frame; to[3] = first_part_size; }",
    ),
    Shown::new(
        "19.1",
        2,
        "",
        "void size_and_scale(PBI *pbi, int *to) { int width, horizontal_scale, height, vertical_scale;",
        "to[0] = width; to[1] = horizontal_scale; to[2] = height; to[3] = vertical_scale; }",
    ),
];

/// What says which lines of such a function are those of the text.
const OPENS: &str = " /* From here on it is the text's … */\n";
const CLOSES: &str = "\n/* … to here. */ ";

/// The blocks that are no C: figures, formulas, a table that only gets its values later, and code with words in it.
const WORDS: [(&str, usize); 7] =
    [("9.1", 1), ("9.5", 1), ("11.3", 1), ("12.2", 1), ("12.2", 2), ("13.3", 2), ("13.3", 4)];

/// The section of the program, which `source` reads.
const PROGRAM: &str = "20.";

/// The file that has all the others.
pub const FILE: &str = "narrative.c";

#[derive(Default)]
pub struct Narrative {
    pub program: Program,
    /// The text without what the program has.
    pub text: String,
}

impl Narrative {
    /// Read the sections before the program, from the text without pages (`rfc_text::corrections::text`).
    pub fn read(rfc: &str) -> Result<Narrative> {
        // The definitions and the statements of each section, in the order of the text.
        let mut defined: Vec<(String, String)> = Vec::new();
        let mut shown: Vec<(String, String)> = Vec::new();
        let (mut text, mut section, mut count) = (Vec::new(), String::new(), 0);
        // The lines of the block that is open.
        let mut block: Option<Vec<&str>> = None;
        let mut known = 0;
        for line in rfc.lines() {
            let Some(own) = &mut block else {
                if let Some((number, _)) = line.split_once(".  ")
                    && !number.is_empty()
                    && number.chars().all(|c| c.is_ascii_digit() || c == '.')
                {
                    (section, count) = (number.to_string(), 0);
                }
                if line.starts_with("   ---- Begin code block") && !section.starts_with(PROGRAM) {
                    (block, count) = (Some(Vec::new()), count + 1);
                } else {
                    text.push(line.to_string());
                }
                continue;
            };
            if !line.starts_with("   ---- End code block") {
                own.push(line.strip_prefix("   ").unwrap_or(line.trim_start()));
                continue;
            }
            let own = block.take().unwrap_or_default();
            if WORDS.contains(&(&*section, count)) {
                known += 1;
                text.push(String::new());
                let rest = own.iter().filter(|line| !line.trim().is_empty());
                text.extend(rest.map(|line| format!("   {line}")));
                text.push(String::new());
                continue;
            }
            let of_block = SHOWN.iter().find(|own| own.section == section && own.block == count);
            let begins = |of: &Shown| own.iter().position(|line| line.starts_with(of.begins));
            let end = of_block
                .map_or(Some(own.len()), |of| if of.begins.is_empty() { Some(0) } else { begins(of) });
            let Some(end) = end else { continue };
            let put = |to: &mut Vec<(String, String)>, own: String| match to.last_mut() {
                Some((of, text)) if *of == section => *text += &own,
                _ => to.push((section.clone(), own)),
            };
            if end > 0 {
                put(&mut defined, own[..end].join("\n") + "\n");
            }
            if let Some(Shown { head, end: last, .. }) = of_block {
                known += 1;
                put(&mut shown, format!("{head}{OPENS}{}{CLOSES}{last}\n", own[end..].join("\n")));
            }
        }
        ensure!(block.is_none(), "§{section}: a block without an end");
        let expected = SHOWN.len() + WORDS.len();
        ensure!(known == expected, "{known} of {expected} blocks are there that define nothing");
        let mut files: Files = [("narrative.h".to_string(), GIVEN.to_string())].into();
        files.insert("statements.h".to_string(), GIVEN_BEHIND.to_string());
        let mut sections = BTreeMap::new();
        let mut index = "#include \"narrative.h\"\n".to_string();
        for (kind, all) in [("section", defined), ("shown", shown)] {
            for (section, own) in all {
                let name = format!("{kind}_{}.h", section.replace('.', "_"));
                index += &format!("#include \"{name}\"\n");
                files.insert(name.clone(), own);
                sections.insert(name, format!("§{section}"));
            }
            if kind == "section" {
                index += "#include \"statements.h\"\n";
            }
        }
        files.insert(FILE.to_string(), index);
        let program = Program { name: "RFC 6386", files, sections, ..Program::default() };
        Ok(Narrative { program, text: text.join("\n") + "\n" })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 068 FR8, spec 004 FR25: what a block defines is a file of its section, what it shows is a function, and a figure stays in the text as one paragraph.
    #[test]
    fn blocks_define_or_show() {
        let sections: std::collections::BTreeSet<&str> =
            SHOWN.iter().map(|own| own.section).chain(WORDS.iter().map(|(section, _)| *section)).collect();
        let mut rfc = String::new();
        for section in &sections {
            rfc += &format!("{section}.  Title\n\n   Words.\n\n");
            for block in 1..=6 {
                let shown = SHOWN.iter().find(|own| own.section == *section && own.block == block);
                let lines = match shown {
                    _ if WORDS.contains(&(section, block)) => "| a |\n\n   | b |".to_string(),
                    Some(own) if own.begins.is_empty() => "x = 1;".to_string(),
                    Some(own) => format!("int a;\n\n   {}2;", own.begins),
                    None => format!("int b_{block};"),
                };
                rfc += &format!("   ---- Begin code block ---\n\n   {lines}\n   ---- End code block ---\n\n");
            }
        }
        rfc += "20.1.  a.c\n\n   ---- Begin code block ---\n   int c;\n   ---- End code block ---\n";
        let own = Narrative::read(&rfc).unwrap();
        let file = |name: &str| own.program.files[name].as_str();
        assert_eq!(
            file("section_8_2.h"),
            "\nint a;\n\n\nint b_2;\n\nint b_3;\n\nint b_4;\n\nint b_5;\n\nint b_6;\n"
        );
        assert!(file("shown_8_2.h").starts_with("int read_ymode(bool_decoder *d) { intra_mbmode Ymode; /* "));
        assert!(file("shown_8_2.h").ends_with(" */\nYmode = 2;\n/* … to here. */ return Ymode; }\n"));
        assert_eq!(file("shown_15_4.h").matches("x = 1;").count(), 3);
        assert_eq!(own.program.sections["shown_13_4.h"], "§13.4");
        let index = file(FILE);
        assert!(
            index.find("section_9_6.h") < index.find("statements.h")
                && index.find("statements.h") < index.find("shown_8_2.h")
        );
        assert!(own.text.contains("9.5.  Title\n\n   Words.\n\n\n   | a |\n   | b |\n\n"));
        assert!(!own.text.contains("x = 1") && !own.text.contains("int a;") && own.text.contains("int c;"));
        assert!(Narrative::read("1.  Title\n").is_err());
    }
}
