//! What is particular to each text that is written in this notation: where its words say what, and what is said about it by hand.

use crate::columns::Place;
use crate::laid;
use crate::tree::Item;

/// A text.
pub struct Spec {
    /// How its modules are called, and how it is in citations: `Av1`.
    pub name: &'static str,
    /// The name of its input.
    pub input: &'static str,
    /// Where it is said who has read what (`readings.txt`), from the root of the repository.
    pub data: &'static str,
    /// What its examples carry out (`carried`): empty where nobody has measured it.
    pub carried: &'static str,
    /// The chapters that say in words what a decoder does. The others say what the words mean, and where the text comes from.
    pub said: &'static [&'static str],
    /// Whether some of it is not read yet: then its Lean is there as far as it goes, a run stops at the first place that is open, and `open` says all of them.
    pub is_begun: bool,
    /// Its slips, what its words mean that the program does not read, what it asks of streams, and what makes the rest of it true.
    pub corrections: &'static str,
    pub readings: &'static str,
    pub checks: &'static str,
    pub marks: &'static str,
    /// The pieces that nothing is made of, by their section, with the reason.
    pub left_out: &'static [(&'static str, usize, &'static str)],
    /// Names in capitals that no table of the text has, by their sections.
    pub without_number: &'static [(&'static str, &'static str)],
    /// The chapters that say what a decoder does.
    pub chapters: &'static [&'static str],
    /// The chapter with tables: words define some by others.
    pub tables: &'static str,
    /// The function by which a frame ends, whose process forgets what was written for this frame alone.
    pub frame_ends: &'static str,
    /// The functions that Lean by hand starts, where the text says in words when each comes. What none of these reaches is run by nobody, and doesn't count.
    pub starts: &'static [&'static str],
    /// Sections whose functions no decoder runs: one of their own, or with a point behind it all that are below it.
    pub not_run: &'static [&'static str],
    /// Sections whose pieces give the text back and become no Lean, for nothing asks for it: by a name, or with a point behind it.
    pub not_written: &'static [&'static str],
    /// The section that says what the elements of a syntax table mean: `7.4.3` for `7.3.3`. Its values for elements that are not there and its formulas belong to
    /// the table.
    pub semantics: fn(&str) -> Option<String>,
    /// The tables whose numbers and names Lean by hand reads, by their units.
    pub printed: &'static [&'static str],
    /// Whether a call can start a process: then the text says beside a function that nothing defines which one it invokes. H.264 invokes its processes by
    /// their sections alone.
    pub calls_start_processes: bool,
    /// Whether its tables say what values are called in the way that AV1's do (`constants`). H.264's have a reader of their own (`columns`).
    pub has_name_tables: bool,
    /// Whether an element that is not there has no value, when the text does not infer one. In AV1 and VP9 one keeps what it had.
    pub forgets: bool,
    /// Whether its sentences, formulas and tables are counted together (`Block::units`): then `readings.txt` can say by its number what a formula or a table does.
    pub counts_together: bool,
    /// The names that are never below 1, so that a quotient of two of them can be rounded up in whole numbers: `Ceil( a ÷ b )`.
    pub at_least_1: &'static [&'static str],
    /// The tables that say what the values of an element are called: the columns of the value and of the name, from 1.
    pub names: &'static [(Place, usize, usize)],
    /// The tables that say which process is meant by each value of an element: the first column has the value, and the second one a name that stands in the title of the process.
    pub modes: &'static [Place],
    /// The sections with arrays that stand in the rows of tables.
    pub arrays_in_rows: &'static [&'static str],
    /// The tables that say what variables are for the values of others, which are in so many of their first columns.
    pub choices: &'static [(Place, usize)],
    /// Whether its tables of numbers have small letters. In AV1 what has small letters is an array of a process, whose values are not the same each time.
    pub has_small_tables: bool,
    /// Whether the elements that a paragraph is about are in bold. Where they are not, they are the names that it begins with.
    pub has_bold_elements: bool,
    /// The section whose tables are first values: that of `x` is called `default_x`.
    pub first_values: Option<&'static str>,
    /// The piece that only names arrays with their sizes.
    pub arrays: Option<(&'static str, usize)>,
    /// What descriptors are called that are not functions of their own: `S` is how a symbol is read.
    pub descriptors: &'static [(&'static str, &'static str)],
    /// What a descriptor does that says nothing of it alone: `u(v)` has as many bits as the words about its element say.
    pub described: Option<fn(&mut Item)>,
    pub symbols: Symbols,
    /// The sections whose formulas are no process of a decoder: they are about time.
    pub formulas: &'static [&'static str],
}

/// Where a text says how its symbols are read.
pub enum Symbols {
    /// One section has the probabilities of each.
    Section(&'static str),
    Trees(Trees),
}

/// The sections that say which tree an element has, which probability each node, how a tree is gone through, and what is counted.
pub struct Trees {
    /// The section above them.
    pub parsing: &'static str,
    pub selection: &'static str,
    pub probabilities: &'static str,
    pub decoding: &'static str,
    pub counting: &'static str,
}

impl Spec {
    pub fn leaves_out(&self, section: &str, piece: usize) -> bool {
        self.left_out.iter().any(|(own, at, _)| *own == section && *at == piece)
    }

    /// Whether an array that the text writes down has the same values each time.
    pub fn is_table(&self, name: &str) -> bool {
        self.has_small_tables || name.starts_with(|c: char| c.is_ascii_uppercase())
    }

    /// Whether a section is among some, or below one of them that has a point behind it.
    pub fn is_among(all: &[&str], section: &str) -> bool {
        all.iter().any(|own| section == *own || own.ends_with('.') && section.starts_with(own))
    }
}

impl Trees {
    pub fn has(&self, section: &str) -> bool {
        [self.parsing, self.selection, self.probabilities, self.decoding, self.counting].contains(&section)
    }
}

pub const AV1: Spec = Spec {
    name: "Av1",
    input: "av1-spec",
    data: "subprojects/codecs/spec-data/av1-spec/2023-06-12",
    carried: "",
    is_begun: false,
    said: &["5", "6", "7", "8", "A", "B", "E"],
    corrections: include_str!("corrections.txt"),
    readings: include_str!("readings.txt"),
    checks: include_str!("checks.txt"),
    marks: include_str!("marks.txt"),
    left_out: &[("4.8", 1, "it shows what the notation looks like")],
    // VBI is an array, one is a slip for another name, and the others are answers of the model of decoders that have no numbers.
    without_number: &[
        ("E.4.6", "INTRA_ONLY"),
        ("E.5.1", "VBI"),
        ("E.5.2", "DECODE_BUFFER_AVAILABLE_LATE"),
        ("E.5.2", "DECODE_EXISTING_FRAME_BUF_EMPTY"),
        ("E.5.2", "DECODE_FRAME_BUF_UNAVAILABLE"),
        ("E.5.2", "DISPLAY_FRAME_LATE"),
        ("E.5.2", "VBI"),
    ],
    chapters: &["5", "6", "7", "8"],
    tables: "9.",
    frame_ends: "decode_frame_wrapup",
    starts: &[],
    // Annex E says how a decoder is judged, and 9.2 how two tables belong together.
    not_run: &["E.", "9.2"],
    not_written: &[],
    semantics: |_| None,
    // Names, layers, levels, the pairs of scan tables, and an example.
    printed: &[
        "4.10.7/table-1",
        "6.7.5/table-1",
        "6.7.5/table-2",
        "9.2/table-1",
        "A.3/table-1",
        "A.3/table-2",
        "A.3/table-3",
    ],
    calls_start_processes: true,
    has_name_tables: true,
    forgets: false,
    counts_together: false,
    at_least_1: &[],
    names: &[],
    modes: &[],
    arrays_in_rows: &[],
    choices: &[],
    has_small_tables: false,
    has_bold_elements: true,
    first_values: None,
    arrays: None,
    descriptors: &[],
    described: None,
    symbols: Symbols::Section("8.3.2"),
    formulas: &["6.4.3", "6.4.4", "A.3", "E."],
};

pub const VP9: Spec = Spec {
    name: "Vp9",
    input: "vp9-bitstream",
    data: "subprojects/codecs/spec-data/vp9-bitstream/0.7",
    carried: "",
    is_begun: false,
    starts: &[],
    said: &["6", "7", "8", "9", "B"],
    corrections: include_str!("vp9/corrections.txt"),
    readings: include_str!("vp9/readings.txt"),
    checks: include_str!("vp9/checks.txt"),
    marks: include_str!("vp9/marks.txt"),
    left_out: &[
        ("4.7", 1, "it shows what the notation looks like"),
        ("8.8", 1, "its last line is a sentence, and `readings.txt` says what the piece does"),
    ],
    without_number: &[],
    chapters: &["7", "8", "9"],
    tables: "10.",
    frame_ends: "",
    not_run: &[],
    not_written: &[],
    semantics: |_| None,
    printed: &["A.1/table-1"],
    calls_start_processes: true,
    has_name_tables: true,
    forgets: false,
    counts_together: false,
    at_least_1: &[],
    names: &[],
    modes: &[],
    arrays_in_rows: &[],
    choices: &[],
    has_small_tables: true,
    has_bold_elements: false,
    first_values: Some("10.5"),
    arrays: Some(("8.3", 1)),
    descriptors: &[("T", "S"), ("B", "read_bool"), ("L", "read_literal")],
    described: None,
    symbols: Symbols::Trees(Trees {
        parsing: "9.3",
        selection: "9.3.1",
        probabilities: "9.3.2",
        decoding: "9.3.3",
        counting: "9.3.4",
    }),
    formulas: &[],
};

pub const H264: Spec = Spec {
    name: "H264",
    input: "h264",
    data: "subprojects/codecs/spec-data/h264/202606",
    carried: include_str!("h264/carried.txt"),
    is_begun: true,
    said: &["6", "7", "8", "9"],
    corrections: include_str!("h264/corrections.txt"),
    readings: include_str!("h264/readings.txt"),
    checks: include_str!("h264/checks.txt"),
    // Its marks are in `spec-data/`, and `counted` judges the rest.
    marks: "",
    left_out: &[],
    // Variables, whose names are capitals with an index.
    without_number: &[
        ("7.4.3", "QS_Y"),
        ("7.4.5", "QP_Y"),
        ("7.4.5", "QP_Y_PREV"),
        ("8.5.12", "QS_C"),
        ("8.5.12", "QS_Y"),
        ("8.5.8", "QP_C"),
        ("8.5.8", "QP_Y"),
        ("8.6.1.1", "QP_Y"),
        ("8.6.1.1", "QS_Y"),
        ("8.6.1.2", "QP_C"),
        ("8.6.1.2", "QS_C"),
        ("8.6.2.1", "QS_Y"),
        ("8.6.2.2", "QS_C"),
        ("E.2.1", "E_B"),
        ("E.2.1", "E_G"),
        ("E.2.1", "E_L"),
        ("E.2.1", "E_M"),
        ("E.2.1", "E_R"),
        ("E.2.1", "E_S"),
        ("E.2.1", "E_Y"),
        ("E.2.1", "K_B"),
        ("E.2.1", "K_R"),
    ],
    chapters: &["6", "7", "8", "9", "E"],
    tables: "none",
    frame_ends: "",
    // `Codecs.H264.unit`, `decodeUnit` and `close`.
    starts: &[
        "nal_unit",
        "rbsp",
        "slice_in_parts",
        "seq_parameter_set_rbsp",
        "pic_parameter_set_rbsp",
        "slice_header",
        "slice_data",
        "process_8_7",
        "begin_picture",
        "end_picture",
        "flush",
        "access_unit_delimiter_rbsp",
        "end_of_seq_rbsp",
        "end_of_stream_rbsp",
        "filler_data_rbsp",
        "sei_rbsp",
    ],
    // How a stream is tested against a buffer, with fractions, by the time of a frame; and the messages that no browser knows (`scope.txt`).
    not_run: &[
        "C.", "D.1.4", "D.1.5", "D.1.9", "D.1.10", "D.1.11", "D.1.12", "D.1.13", "D.1.14", "D.1.15",
        "D.1.16", "D.1.17", "D.1.18", "D.1.19", "D.1.20", "D.1.22", "D.1.23", "D.1.24", "D.1.25", "D.1.26",
        "D.1.27", "D.1.28", "D.1.30", "D.1.33", "D.1.34", "D.1.35.", "D.1.36", "D.1.37", "D.1.38", "D.2.",
        "D.3.", "E.2.",
    ],
    not_written: &[
        "C.", "D.1.4", "D.1.5", "D.1.9", "D.1.10", "D.1.11", "D.1.12", "D.1.13", "D.1.14", "D.1.15",
        "D.1.16", "D.1.17", "D.1.18", "D.1.19", "D.1.20", "D.1.22", "D.1.23", "D.1.24", "D.1.25", "D.1.26",
        "D.1.27", "D.1.28", "D.1.30", "D.1.33", "D.1.34", "D.1.35.", "D.1.36", "D.1.37", "D.1.38", "D.2.",
        "D.3.", "E.2.", "F.", "G.", "H.", "I.",
    ],
    semantics: laid::semantics,
    printed: &[],
    calls_start_processes: false,
    has_name_tables: false,
    forgets: true,
    counts_together: true,
    // A picture has at least one unit, by its width and height in §7.4.2.1.1, and the rate is an element plus 1 (§7.4.2.2).
    at_least_1: &["PicSizeInMapUnits", "SliceGroupChangeRate"],
    names: &[(("7.4.3", 10), 1, 2), (("E.2.1", 6), 1, 2)],
    modes: &[("8.3.1.1", 4), ("8.3.2.1", 4), ("8.3.3", 23), ("8.3.4", 32)],
    arrays_in_rows: &["7.4.2.1.1"],
    choices: &[(("6.2", 13), 2)],
    has_small_tables: true,
    has_bold_elements: false,
    first_values: None,
    arrays: None,
    descriptors: &[],
    described: Some(laid::described),
    symbols: Symbols::Section("none"),
    formulas: &[],
};
