//! RFC 7932, for what it says formally (spec 062 FR1, FR10): the alphabets and the codes of code lengths (§3), distances (§4),
//! insert-and-copy lengths (§5), block counts (§6), contexts (§7), the static dictionary with its transformations (§8, appendices A
//! and B), the headers (§9), and its code in C. What the text gives a check value for is held to it.

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::c::{Bound, Source, equations, function_of, function_of_bytes};
use rfc_text::phrases::{number, numbers};
use rfc_text::reading::Reading;

use crate::deflate::{codes_from_lengths, repeated_lengths};
use crate::layout;
use crate::lean::{self, Module, bits, field, list, tuples, wrapped};
use crate::ranges::{conventions, range, ranges};
use crate::reasons::*;

/// The elementary transformations, in the order of their values in appendix B.
pub const ELEMENTARY: [&str; 21] = [
    "Identity",
    "FermentFirst",
    "FermentAll",
    "OmitFirst1",
    "OmitFirst2",
    "OmitFirst3",
    "OmitFirst4",
    "OmitFirst5",
    "OmitFirst6",
    "OmitFirst7",
    "OmitFirst8",
    "OmitFirst9",
    "OmitLast1",
    "OmitLast2",
    "OmitLast3",
    "OmitLast4",
    "OmitLast5",
    "OmitLast6",
    "OmitLast7",
    "OmitLast8",
    "OmitLast9",
];

/// Appendix C, as the code of the text there says. It is what the values that the text gives are compared with.
fn crc32(bytes: &[u8]) -> u32 {
    !bytes.iter().fold(!0, |crc, byte| {
        (0..8).fold(crc ^ u32::from(*byte), |c, _| if c & 1 == 1 { 0xedb8_8320 ^ (c >> 1) } else { c >> 1 })
    })
}

/// Holds bytes to the length and the check value that the text gives for them.
fn hold(what: &str, bytes: &[u8], length: u64, check: u64) -> Result<()> {
    let found = (bytes.len() as u64, u64::from(crc32(bytes)));
    ensure!(
        found == (length, check),
        "{what} has {} bytes with the check value {:#010x}, and not {length} with {check:#010x}",
        found.0,
        found.1
    );
    Ok(())
}

/// The Lean files, by their names in the directory. Each section is read from top to bottom.
pub fn files(rfc: &mut Reading) -> Result<Vec<(String, String)>> {
    let module = |name, about| Module::new("Brotli", name, "7932", about);
    let mut examples =
        module("Examples", "The examples of RFC 7932 (§1.5, §2, §3, §7.3, §9.2).").within("Examples");
    elements(rfc, &mut examples)?;
    layout::example(rfc, &mut examples)?;
    let (steps, of_codes) = codes_from_lengths(rfc, "§3.1", "§3.2")?;
    of_codes.put(&mut examples, "§3.1", "§3.2");
    let mut tables = module("Tables", "The codes and tables of RFC 7932 §3 to §7 and §9.");
    tables = tables.import("Compression.Fields");
    alphabets(rfc, &mut tables)?;
    simple_codes(rfc, &mut tables, &mut examples)?;
    complex_codes(rfc, &mut tables, &mut examples)?;
    distances(rfc, &mut tables)?;
    lengths(rfc, &mut tables)?;
    block_counts(rfc, &mut tables)?;
    let mut contexts = module("Contexts", "The context IDs of literals (RFC 7932 §7.1).");
    self::contexts(rfc, &mut contexts)?;
    let transform = context_maps(rfc, &mut tables, &mut examples)?;
    let mut dictionary = module("Dictionary", "The static dictionary (RFC 7932 §8, appendix A).");
    dictionary = dictionary.import("Compression.Packed");
    words(rfc, &mut dictionary)?;
    let mut transforms = module(
        "Transforms",
        "The transformations of the words of the static dictionary (RFC 7932 §8, appendix B).",
    );
    let ferment = transformations(rfc, &mut transforms)?;
    headers(rfc, &mut tables, &mut examples)?;
    let mut code = module("Code", "The code in C of RFC 7932 (§3.2, §7.3, §8, §11.1, appendix C).");
    self::code(rfc, &steps, [&transform, &ferment], &mut code)?;
    registration(rfc, &mut tables)?;
    left_out(rfc)?;
    Ok([tables, contexts, dictionary, transforms, code, examples].map(Module::file).to_vec())
}

/// "For the sake of completeness, we always include the whole text of the relevant parts of RFC 1951" (§1.2): these sentences are RFC
/// 1951's in other words, and the library quotes them from there.
pub fn same(rfc: &mut Reading, deflate: &Reading) -> Result<()> {
    let words = [
        ("machines that store", "machines which store"),
        ("most and least significant bit (lsb)", "most- and least-significant bit"),
        ("most significant bit (msb)", "most-significant bit"),
        ("most to least significant", "most- to least-significant"),
        ("most significant", "most-significant"),
        ("least significant", "least-significant"),
        ("byte rather than bit oriented", "byte- rather than bit-oriented"),
        ("block format below as", "block format in below, as"),
        ("Therefore, we must specify", "We must therefore specify"),
        ("other than prefix codes", "other than Huffman codes"),
        ("Prefix codes are packed", "Huffman codes are packed"),
        ("msb-to-lsb order and prefix codes", "MSB-to-LSB order and Huffman codes"),
        ("relative lsb position", "relative LSB position"),
        ("labeled 0 and 1, and in which", "labeled 0 and 1 and in which"),
        ("alphabet. The code for a symbol", "alphabet; then the code for a symbol"),
        ("the compressed stream by walking", "an encoded input stream by walking"),
        ("the next compressed data bit", "the next input bit"),
        ("the canonical prefix code for", "the Huffman code for"),
    ];
    for (section, other, beginnings) in [
        ("§1.5", "§1.5", &["Byte: 8 bits", "For this specification, a byte"][..]),
        (
            "§1.5",
            "§3.1",
            &[
                "Bytes stored within",
                "However, a byte considered",
                "In the diagrams below",
                "Within a computer",
                "All multi-byte",
            ],
        ),
        (
            "§1.5.1",
            "§3.1.1",
            &[
                "This document does not address",
                "However, we describe",
                "Therefore, we must specify",
                "* Data elements are packed",
                "* Data elements other than",
                "* Prefix codes are packed",
                "In other words, if one were",
            ],
        ),
        (
            "§3.1",
            "§3.2.1",
            &[
                "Prefix coding represents",
                "We define a prefix code",
                "The code for a symbol",
                "A parser can decode",
            ],
        ),
        (
            "§3.2",
            "§3.2.2",
            &[
                "* All codes of a given",
                "* Shorter codes",
                "Given this rule",
                "The following algorithm",
                "The code lengths are initially",
                "1) Count the number",
                "Let bl_count[N]",
            ],
        ),
    ] {
        rfc.same(section, beginnings, (deflate, other), &words)?;
    }
    Ok(())
}

/// What the text says and the library does not.
fn left_out(rfc: &mut Reading) -> Result<()> {
    let all: &[(&str, &str, &[&str])] = &[
        (
            "§1.1",
            PURPOSE,
            &[
                "* compresses data with",
                "* decompresses much faster",
                "The data format defined by",
                "* allow random access",
                "* compress specialized data",
            ],
        ),
        ("§1.5", REFERS, &["See below"]),
        (
            "§2",
            EXAMPLE,
            &[
                "Consider the following example:",
                "The meta-block here has four",
                "Here we separate out each",
                "Each square-bracketed group",
                "For the above example, the physical",
                "where xBlockSwitch(t, n)",
                "In this example, note that",
                "It does not follow the last distance",
            ],
        ),
        (
            "§2",
            REPEATS,
            &[
                "For example, the prefix code to use",
                "Similarly, the prefix code to use",
                "The prefix code to use to decode IaC3",
            ],
        ),
        ("§3.1", INTRODUCES, &["For example:"]),
        ("§3.1", NAMES, &["Given an alphabet with known", "Such a prefix code is called"]),
        ("§3.1", REFERS, &["(See [HUFFMAN]", "Again, see [HUFFMAN]"]),
        ("§3.1", REMARK, &["This constraint complicates"]),
        (
            "§3.2",
            INTRODUCES,
            &["After step 1, we have:", "Step 2 computes the following", "Step 3 produces the following"],
        ),
        ("§3.3", INTRODUCES, &["The following table summarizes"]),
        ("§3.4", INTRODUCES, &["The format of the simple prefix code", "The (non-zero) code lengths"]),
        ("§3.5", INTRODUCES, &["The alphabet for code lengths", "We can now define the format"]),
        (
            "§4",
            INTRODUCES,
            &["As described in Section 2", "In this section, we provide", "We will also use the following"],
        ),
        (
            "§5",
            INTRODUCES,
            &[
                "As described in Section 2",
                "This section provides the details",
                "The symbols of the insert length",
                "The symbols of the copy length",
                "To convert an insert-and-copy length",
            ],
        ),
        ("§6", INTRODUCES, &["The symbols of the block count code"]),
        ("§7", INTRODUCES, &["As described in Section 2", "This section specifies how"]),
        ("§7.1", INTRODUCES, &["There are four methods", "The lengths and the CRC-32"]),
        ("§7.3", INTRODUCES, &["We can now define the format"]),
        (
            "§8",
            INTRODUCES,
            &[
                "The number of static dictionary words for",
                "DOFFSET and DICTSIZE are defined",
                "The offset of a word within",
                "Each word transformation has",
                "The form of these elementary",
            ],
        ),
        ("§9.1", INTRODUCES, &["The stream header has only"]),
        ("§9.2", INTRODUCES, &["The format of the meta-block header is"]),
        ("§13", INTRODUCES, &["The \"HTTP Content Coding Registry\""]),
        ("§A", INTRODUCES, &["The number of words for each length"]),
        ("§B", CHECKED, &["In order to generate a length", "The byte sequences that represent"]),
        ("§C", OF_C, &["For the purpose of this specification"]),
    ];
    for (section, why, beginnings) in all {
        rfc.skip(section, why, beginnings)?;
    }
    rfc.skip_section("§1.2", AUDIENCE)?;
    rfc.skip_section("§9", INTRODUCES)?;
    rfc.skip_section("§11", "it says that what is below it is no part of the format")?;
    rfc.skip_section("§D", REFERS)
}

/// §3.3.
fn alphabets(rfc: &mut Reading, out: &mut Module) -> Result<()> {
    let mut sizes = Vec::new();
    for (name, own, what) in [
        ("literal", "literalAlphabet", "literals"),
        ("insert-and-copy length", "commandAlphabet", "insert-and-copy lengths"),
        ("block count", "blockCountAlphabet", "block counts"),
    ] {
        let [size] = rfc.numbers::<1>("§3.3", &format!("For {name} codes, the alphabet size is {{n}}."))?;
        out.define(own, &format!("The size of the alphabet of {what} (§3.3)."), "Nat", size);
        sizes.push(size.to_string());
    }
    let table = rfc.boxed("§3.3", &["Prefix Code", "Alphabet Size", "Definition"])?;
    let distance = "16 + NDIRECT + (48 << NPOSTFIX)";
    let expected = [
        ["literal", &sizes[0], ""],
        ["distance", distance, "Section 4"],
        ["insert-and-copy length", &sizes[1], "Section 5"],
        ["block count", &sizes[2], "Section 6"],
        ["block type", "NBLTYPESx + 2, (where x is I, L, or D)", "Section 6"],
        ["context map", "NTREESx + RLEMAXx (where x is L or D)", "Section 7"],
    ];
    ensure!(table.rows == expected, "the alphabets are {:?}", table.rows);
    let size = equations(&format!("size = {distance}"), &[])?;
    out.put("\n/-- The size of the alphabet of distances (§3.3). -/\n");
    out.put(&function_of("distanceAlphabet", "size", &["NPOSTFIX", "NDIRECT"], &size)?);
    Ok(())
}

/// How many bits tell the two kinds of prefix codes apart (§3.4, §3.5).
const KIND: u64 = 2;

/// §3.4.
fn simple_codes(rfc: &mut Reading, out: &mut Module, examples: &mut Module) -> Result<()> {
    let [kind, simple] = rfc.numbers::<2>("§3.4", "{n} bits: value of {n} indicates a simple prefix code")?;
    ensure!(kind == KIND, "{kind} bits tell the kinds of prefix codes apart");
    out.define("kindBits", "How many bits tell a simple prefix code from a complex one (§3.4).", "Nat", kind);
    out.define("simpleKind", "\"value of 1 indicates a simple prefix code\" (§3.4).", "Nat", simple);
    let [symbols, less] =
        rfc.numbers::<2>("§3.4", "{n} bits: NSYM - {n}, where NSYM = number of symbols coded")?;
    let count = format!("⟨{}, {less}, {}⟩", field(0, symbols - 1), less + (1 << symbols) - 1);
    out.define("NSYM", "NSYM: the \"number of symbols coded\" (§3.4).", "Count", count);
    let [select, all] = rfc.numbers::<2>("§3.4", "{n} bit: tree-select, present only for NSYM = {n}")?;
    ensure!(select == 1 && all == 4, "tree-select has {select} bits, for {all} symbols");
    let [bits] =
        rfc.numbers::<1>("§3.4", "For example, for the alphabet of literal bytes, ALPHABET_BITS is {n}.")?;
    let about = "ALPHABET_BITS \"for the alphabet of literal bytes\" (§3.4).";
    examples.define("literalBits", about, "Nat", bits);
    rfc.says("§3.4", "if NSYM = 1, the code length for the one symbol is zero")?;
    let two = numbers(&rfc.says("§3.4", "if NSYM = 2, both symbols have code length {ns}.")?[0])?;
    let three = numbers(
        &rfc.says(
            "§3.4",
            "if NSYM = 3, the code lengths for the symbols are {ns} in the order they appear in the representation of the simple prefix \
             code.",
        )?[0],
    )?;
    let four = "if NSYM = 4, the code lengths (in order of symbols decoded) depend on the tree-select bit: {ns} (tree-select bit 0), or {ns} (tree-select bit 1).";
    let four = rfc.says("§3.4", four)?;
    let four: Vec<Vec<u64>> = four.iter().map(|one| numbers(one)).collect::<Result<_>>()?;
    let own = [vec![0], [two[0]].repeat(2), three, four[0].clone(), four[1].clone()];
    ensure!(
        own.iter().zip([1, 2, 3, 4, 4]).all(|(lengths, count)| lengths.len() == count),
        "{own:?} are other lengths"
    );
    let shown: Vec<String> = own.iter().map(|lengths| list(lengths, 4)).collect();
    let about = "The code lengths of the symbols of a simple prefix code \"in the order they appear\": for one, two and three, and for \
                 four without tree-select and with it (§3.4).";
    out.define("simpleLengths", about, "Array (List Nat)", format!("#{}", list(&shown, 5)));

    Ok(())
}

/// §3.5.
fn complex_codes(rfc: &mut Reading, out: &mut Module, examples: &mut Module) -> Result<()> {
    let [first, last, a, b] = rfc.numbers::<4>("§3.5", "{n}..{n}: Represent code lengths of {n}..{n}")?;
    ensure!((first, a) == (0, 0) && last == b, "the code lengths are others");
    out.define("mostCodeLength", "The longest code (§3.5).", "Nat", last);
    let first = "{n}: Copy the previous non-zero code length {n}..{n} times. The next {n} bits indicate repeat length ({n} = {n}, ... , {n} = {n})";
    let second = "{n}: Repeat a code length of 0 for {n}..{n} times. The next {n} bits indicate repeat length ({n} = {n}, ... , {n} = {n})";
    let (mut repeats, mut again) = (Vec::new(), Vec::new());
    for (i, sentence) in [first, second].into_iter().enumerate() {
        let [code, least, most, bits, zero, of_zero, all, of_all] = rfc.numbers::<8>("§3.5", sentence)?;
        ensure!(
            code == last + 1 + i as u64
                && most == least + (1 << bits) - 1
                && (zero, of_zero, all, of_all) == (0, least, (1 << bits) - 1, most),
            "the code {code} is another one"
        );
        repeats.push([least, bits]);
        if i == 0 {
            let [length, a, b] = rfc.numbers::<3>(
                "§3.5",
                "If this is the first code length, or all previous code lengths are zero, a code length of {n} is repeated {n}..{n} times.",
            )?;
            ensure!([a, b] == [least, most], "the first code length is repeated {a} to {b} times");
            let about = "What is repeated when there is no length before that is not zero (§3.5).";
            out.define("firstCodeLength", about, "Nat", length);
        }
        let sentence = "A repeated code length code of {n} modifies the repeat count of the previous one as follows: repeat count = ({n} * \
                        (repeat count - {n})) + ({n}..{n} on the next {n} bits)";
        let sentence = sentence.replacen("{n}", &code.to_string(), 1);
        let [times, less, a, b, next] = rfc.numbers::<5>("§3.5", &sentence)?;
        ensure!([a, b, next] == [least, most, bits], "the code {code} is another one when it comes again");
        again.push([times, less]);
        if i == 0 {
            // `1 + 4 * (6 - 2) + 5`: the first one, what both together make of the first repeat, and what the second one adds.
            let example = repeated_lengths(rfc, "§3.5", " * ({n} - {n}) + {n})")?;
            let [a, b] = example.extra.map(|extra| least + extra);
            ensure!(
                example.sum == [times, a, less, b] && example.count == 1 + times * (a - less) + b,
                "the example has {:?}",
                example.sum
            );
            example.put(examples, "§3.5");
        }
    }
    let about = "The symbols of the code of code lengths after those of the lengths, which repeat one: how often at least, and how many \
                 bits say how much more often (§3.5).";
    out.define("repeats", about, "Array (Nat × Nat)", format!("#{}", list(&tuples(&repeats), 4)));
    let about = "What \"modifies the repeat count of the previous one\" when such a symbol comes again: \"repeat count = (4 * (repeat \
                 count - 2))\" and so on, and what it adds (§3.5).";
    out.define("repeatsAgain", about, "Array (Nat × Nat)", format!("#{}", list(&tuples(&again), 4)));

    let codes = rfc.columns("§3.5", &["Symbol", "Code"])?;
    let about = "The \"variable-length code\" of the lengths in the code of code lengths, \"as it appears in the compressed data, where \
                 the bits are parsed from right to left\": each length with its bits, the first one first (§3.5).";
    out.define("codeLengthLengths", about, "List (Nat × List Nat)", patterns(&codes.rows)?);
    let skips = "{n} bits: HSKIP, the number of skipped code lengths, can have values of {n}, {n}, or {n}.";
    let [skip, none, two, three] = rfc.numbers::<4>("§3.5", skips)?;
    ensure!(skip == KIND, "HSKIP has {skip} bits, and what tells the kinds apart {KIND}");
    let order = "Code lengths for symbols in the code length alphabet given just above, in the order: {ns}.";
    let order = numbers(&rfc.says("§3.5", order)?[0])?;
    let mut sorted = order.clone();
    sorted.sort_unstable();
    ensure!(sorted == (0..=17).collect::<Vec<u64>>(), "the order has not each of the 18 code lengths once");
    let about = "The order in which the lengths of the code of code lengths come (§3.5).";
    out.define("order", about, "List Nat", list(&order, 19));
    // What HSKIP leaves out is the beginning of the order.
    let sentence = "If HSKIP is {n}, then the code lengths for symbols {n} and {n} are zero, and the first code length is for symbol {n}.";
    let [of_two, one, second, next] = rfc.numbers::<4>("§3.5", sentence)?;
    let sentence = "If HSKIP is {n}, then the code length for symbol {n} is also zero, and the first code length is for symbol {n}.";
    let [of_three, more, last_] = rfc.numbers::<3>("§3.5", sentence)?;
    ensure!(
        [none, two, three] == [0, 2, 3]
            && [of_two, of_three] == [two, three]
            && order.starts_with(&[one, second, next, last_])
            && more == next,
        "HSKIP leaves out others"
    );
    let bits_and_lengths = "The code lengths of code length symbols are between {n} and {n}, and they are represented with {n}..{n} bits \
                            according to the variable-length code above.";
    let own = rfc.numbers::<4>("§3.5", bits_and_lengths)?;
    let widths = codes.rows.iter().map(|row| row[1].len() as u64);
    let (least, most) = (widths.clone().min().unwrap_or(0), widths.max().unwrap_or(0));
    ensure!(
        own == [0, codes.rows.len() as u64 - 1, least, most],
        "the lengths {own:?} are not those of the table"
    );
    out.define("longestLengthCode", "The longest code of a code length (§3.5).", "Nat", own[1]);
    // Both sums are what the longest codes take: 32 >> 5 is 1, and so is 32768 >> 15.
    for (name, longest, what, whole, sentence) in [
        (
            "codeLengthSpace",
            own[1],
            "the code of code lengths",
            "the sum of",
            "In this case, the sum of ({n} >> code length) over all the non-zero code lengths must equal to {n}.",
        ),
        (
            "codeSpace",
            last,
            "a code",
            "The sum of",
            "The sum of ({n} >> code length) over all the non-zero code lengths in the alphabet, including those encoded using repeat \
             code(s) of 16, must be equal to {n}.",
        ),
    ] {
        let [space, sum] = rfc.numbers::<2>("§3.5", sentence)?;
        ensure!(space == sum && space == 1 << longest, "{what} uses up {sum} of {space}");
        let about = format!("What {what} has to use up: \"{whole} ({space} >> code length)\" (§3.5).");
        out.define(name, &about, "Nat", space);
    }
    Ok(())
}

/// Values with their bits "as it appears in the compressed data, where the bits are parsed from right to left": the last one is the
/// first of the stream.
fn patterns(rows: &[Vec<String>]) -> Result<String> {
    let shown = |row: &Vec<String>| -> Result<String> {
        Ok(format!("({}, {})", number(&row[0])?, bits_from_right(&row[1])?))
    };
    Ok(list(&rows.iter().map(shown).collect::<Result<Vec<_>>>()?, 6))
}

/// §4.
fn distances(rfc: &mut Reading, out: &mut Module) -> Result<()> {
    let ranges = "To convert a distance code and associated extra bits to a backward distance, we need the sequence of past distances and two \
                  additional parameters: the number of \"postfix bits\", denoted by NPOSTFIX ({n}..{n}), and the number of direct distance codes, denoted by NDIRECT \
                  ({n}..{n}).";
    // They follow from how many bits both have in a header (§9.2), which `widths_of_fields` reads.
    ensure!(rfc.numbers::<4>("§4", ranges)? == [0, 3, 0, 15 << 3], "NPOSTFIX and NDIRECT have other ranges");
    let mask = equations(&rfc.paragraph("§4", "POSTFIX_MASK =")?.text(), &[])?;
    let special =
        "The first {n} distance symbols are special symbols that reference past distances as follows:";
    ensure!(rfc.numbers::<1>("§4", special)? == [16], "another number of special symbols");
    // What each special symbol stands for: one of the last four distances, and how much more or less.
    let names =
        ["last distance", "second-to-last distance", "third-to-last distance", "fourth-to-last distance"];
    let mut special: Vec<String> = Vec::new();
    let lines = rfc.paragraph("§4", "0: last distance")?;
    for (i, line) in lines.lines.iter().enumerate() {
        let said =
            line.trim().strip_prefix(&format!("{i}: ")).with_context(|| format!("`{line}` is not {i}"))?;
        let (own, more) = match said
            .rsplit_once(" - ")
            .map(|(own, more)| (own, -1, more))
            .or_else(|| said.rsplit_once(" + ").map(|(own, more)| (own, 1, more)))
        {
            Some((own, sign, more)) => (own, sign * i64::try_from(number(more)?)?),
            None => (said, 0),
        };
        let of =
            names.iter().position(|name| *name == own).with_context(|| format!("no distance `{own}`"))?;
        special.push(format!("({of}, {more})"));
    }
    ensure!(special.len() == 16, "{} special symbols", special.len());
    let about = "The \"special symbols that reference past distances\": which one, 0 for the last and 1 for the second-to-last, and how \
                 much more it is (§4).";
    out.define("specialDistances", about, "Array (Nat × Int)", format!("#{}", list(&special, 8)));
    let first = "The ring buffer of the four last distances is initialized by the values {ns}, and {n} (i.e., the fourth-to-last is set to {n}, the third-to-last to {n}, the \
                 second-to-last to {n}, and the last distance to {n}) at the beginning of the *stream* (as opposed to the beginning of the \
                 meta-block), and it is not reset at meta-block boundaries.";
    let values = rfc.says("§4", first)?;
    let mut ring = numbers(&values[0])?;
    ring.push(number(&values[1])?);
    let own: Vec<u64> = values[2..].iter().map(|value| number(value)).collect::<Result<_>>()?;
    ensure!(own == ring && ring.len() == 4, "the last distances are {ring:?} and {own:?}");
    ring.reverse();
    let about = "The last distances at the beginning of a stream, the last one first (§4).";
    out.define("firstDistances", about, "List Nat", list(&ring, 4));
    let about = rfc.quote("§4", &["Distance symbols 16 + NDIRECT and greater"])?;
    let count = equations(&rfc.paragraph("§4", "ndistbits =")?.text(), &[])?;
    out.put(&format!("\n/-- {} -/\n", wrapped(&format!("{about}."))));
    out.put(&function_of("ndistbits", "ndistbits", &["NPOSTFIX", "NDIRECT", "dcode"], &count)?);
    let about = rfc.quote("§4", &["Given a distance symbol \"dcode\""])?;
    let distance = equations(&rfc.paragraph("§4", "hcode =")?.text(), &[])?;
    out.put(&format!("\n/-- {} -/\n", wrapped(&format!("{about}."))));
    let all: Vec<_> = mask.into_iter().chain(count).chain(distance).collect();
    out.put(&function_of("distance", "distance", &["NPOSTFIX", "NDIRECT", "dcode", "dextra"], &all)?);
    Ok(())
}

/// §5.
fn lengths(rfc: &mut Reading, out: &mut Module) -> Result<()> {
    let head = ["Code", "Extra Bits", "Lengths"].repeat(3);
    let insert = ranges(&rfc.columns_with_gaps("§5", &head)?, 0, 0, None).context("the insert lengths")?;
    let copy = ranges(&rfc.columns_with_gaps("§5", &head)?, 0, 2, None).context("the copy lengths")?;
    let about = "The first length and the number of extra bits of each insert length code (§5).";
    out.define("insertLengths", about, "Array (Nat × Nat)", format!("#{}", list(&tuples(&insert), 12)));
    let about = "The first length and the number of extra bits of each copy length code (§5).";
    out.define("copyLengths", about, "Array (Nat × Nat)", format!("#{}", list(&tuples(&copy), 12)));

    // The table whose cells are the insert-and-copy length codes: "both 8 values long".
    let drawing = rfc.paragraph("§5", "Insert")?;
    let words = |line: &String| line.split_whitespace().collect::<Vec<_>>().join(" ");
    let [first, second, third, rows @ ..] = &drawing.lines[..] else { bail!("no headings") };
    ensure!(words(first) == "Insert" && words(second) == "length Copy length code", "other headings");
    let columns = third.trim().strip_prefix("code ").context("no columns")?;
    let columns: Vec<(u64, u64)> = columns.split_whitespace().map(range).collect::<Result<_>>()?;
    ensure!(
        columns.iter().all(|(first, last)| *last == first + 7),
        "a column has not eight codes: {columns:?}"
    );
    let mut cells = Vec::new();
    let mut implicit = None;
    let is_apart = |line: &str| line.chars().all(|c| "+-| ".contains(c));
    // Around each row are lines without a word, and those between two rows have as many boxes as the longer one.
    let lines: Vec<&str> = rows.iter().map(|line| line.trim()).collect();
    ensure!(lines.len() % 4 == 1, "the box of the last row is open");
    for (i, line) in lines.iter().enumerate() {
        if is_apart(line) {
            let boxes = |line: &str| line.matches('|').count().saturating_sub(1);
            let expected = match i % 4 {
                0 => {
                    let above = i.checked_sub(2).map_or(0, |at| boxes(lines[at]));
                    let below = lines.get(i + 2).map_or(0, |line| boxes(line));
                    format!("+{}", "----------+".repeat(above.max(below)))
                }
                _ => {
                    let own = boxes(lines.get(if i % 4 == 1 { i + 1 } else { i - 1 }).context("half a row")?);
                    format!("|{}", "          |".repeat(own))
                }
            };
            ensure!(*line == expected, "`{line}` is where `{expected}` should be");
            continue;
        }
        ensure!(i % 4 == 2, "a row is not between two lines of its box");
        let (cells_of_row, after) = line.rsplit_once('|').context("a row without cells")?;
        let mut parts = cells_of_row.split('|').map(str::trim);
        let row = range(parts.next().context("a row without its codes")?)?;
        ensure!(row.1 == row.0 + 7, "the insert length codes {row:?} are not eight");
        for (column, cell) in columns.iter().zip(parts) {
            let (first, last) = range(cell)?;
            ensure!(last == first + 63, "`{cell}` has not 64 values");
            cells.push((first, row.0, column.0));
        }
        if !after.trim().is_empty() {
            ensure!(after.trim() == "<--- distance symbol 0" && implicit.is_none(), "`{after}` behind a row");
            implicit = Some(cells.len() as u64 * 64);
        }
    }
    cells.sort_unstable();
    ensure!(
        cells.iter().enumerate().all(|(i, cell)| cell.0 == 64 * i as u64) && cells.len() == 11,
        "the cells have a gap"
    );
    let cells: Vec<[u64; 2]> = cells.iter().map(|(_, insert, copy)| [*insert, *copy]).collect();
    let about = "The table of §5 by its cells of 64 values: the first insert length code and the first copy length code of each.";
    out.define("cells", about, "Array (Nat × Nat)", format!("#{}", list(&tuples(&cells), 11)));
    let [low, high] = rfc.numbers::<2>(
        "§5",
        "The copy length code within its range is determined by bits {n}..{n} (counted from the lsb) of the insert-and-copy length code.",
    )?;
    let of = "The copy length code within its range (§5).";
    out.define("copyCode", of, "Field", field(low, high));
    let [low, high] = rfc.numbers::<2>(
        "§5",
        "The insert length code within its range is determined by bits {n}..{n} (counted from the lsb) of the insert-and-copy length code.",
    )?;
    out.define("insertCode", "The insert length code within its range (§5).", "Field", field(low, high));
    let [first, last] = rfc.numbers::<2>(
        "§5",
        "If the insert-and-copy length code is between {n} and {n}, the distance code of the command is set to zero (the last distance reused).",
    )?;
    ensure!(
        first == 0 && implicit == Some(last + 1),
        "{last} is not the last code with an implicit distance"
    );
    let about = "How many insert-and-copy length codes come first for which \"the distance code of the command is set to zero\" (§5).";
    out.define("implicitDistances", about, "Nat", last + 1);
    Ok(())
}

/// §6.
fn block_counts(rfc: &mut Reading, out: &mut Module) -> Result<()> {
    let sizes = "From this it follows that the alphabet size of literal, insert-and-copy length, and distance block type codes is NBLTYPESL \
                 + {n}, NBLTYPESI + {n}, and NBLTYPESD + {n}, respectively.";
    let [more, commands, distances] = rfc.numbers::<3>("§6", sizes)?;
    // §3.3 has the same number.
    ensure!([more, commands, distances] == [2; 3], "the alphabets of block types have others");
    let about = "How many symbols the alphabet of block types has besides one for each type (§3.3, §6).";
    out.define("blockTypeSymbols", about, "Nat", more);
    let head = ["Code", "Extra Bits", "Lengths"].repeat(3);
    let counts = ranges(&rfc.columns_with_gaps("§6", &head)?, 0, 1, None).context("the block counts")?;
    let about = "The first count and the number of extra bits of each block count code (§6).";
    out.define("blockCounts", about, "Array (Nat × Nat)", format!("#{}", list(&tuples(&counts), 12)));
    Ok(())
}

/// §7.3. Gives the inverse move-to-front transform, in C.
fn context_maps(rfc: &mut Reading, out: &mut Module, examples: &mut Module) -> Result<String> {
    let sizes =
        "The size of the context map is {n} * NBLTYPESL for literals, and {n} * NBLTYPESD for distances.";
    let own = rfc.numbers::<2>("§7.3", sizes)?;
    let arrays = "CMAPL[0..({n} * NBLTYPESL - 1)] CMAPD[0..({n} * NBLTYPESD - 1)]";
    let index = "The index of the prefix code for encoding a literal or distance code with block type, BTYPE_x, and context ID, CIDx, is: \
                 index of literal prefix code = CMAPL[{n} * BTYPE_L + CIDL] index of distance prefix code = CMAPD[{n} * BTYPE_D + CIDD]";
    for sentence in [arrays, index] {
        ensure!(
            rfc.numbers::<2>("§7.3", sentence)? == own,
            "the maps have not {own:?} values in `{sentence}`"
        );
    }
    // As many as there are context IDs (§7.1, §7.2).
    ensure!(own == [64, 4], "the maps have {own:?} values for a block type");
    for (name, count, about) in [
        (
            "literalContexts",
            own[0],
            "How many context IDs literals have: CMAPL has 64 * NBLTYPESL values (§7.3).",
        ),
        (
            "distanceContexts",
            own[1],
            "How many context IDs distances have: CMAPD has 4 * NBLTYPESD values (§7.3).",
        ),
    ] {
        out.define(name, about, "Nat", count);
    }
    let symbols = "0: value zero 1: repeat a zero {n} to {n} times, read {n} bit for repeat length 2: repeat a zero {n} to {n} times, read {n} \
                   bits for repeat length ... RLEMAX: repeat a zero (1 << RLEMAX) to (1 << (RLEMAX+1))-1 times, read RLEMAX bits for \
                   repeat length RLEMAX + 1: value 1 ... RLEMAX + NTREES - 1: value NTREES - 1";
    ensure!(
        rfc.numbers::<6>("§7.3", symbols)? == [2, 3, 1, 4, 7, 2],
        "the symbols 1 and 2 are not like the others"
    );
    let sentence = "{n}..{n} bits: RLEMAX, 0 is encoded with one 0 bit, and values {n}..{n} are encoded with bit pattern {w} (so {w} is {n})";
    let values = rfc.says("§7.3", sentence)?;
    let own: Vec<u64> = values[..4].iter().map(|value| number(value)).collect::<Result<_>>()?;
    let bits = values[4].strip_suffix('1').filter(|more| more.chars().all(|c| c == 'x'));
    let bits = bits.context("another bit pattern")?.len() as u64;
    ensure!(own == [1, bits + 1, 1, 1 << bits], "the code of RLEMAX has {own:?} and {bits} bits");
    let about = "How many bits RLEMAX has after the first one, when it is not 0 (§7.3).";
    out.define("runBits", about, "Nat", bits);
    let about = "The bits of RLEMAX in the example, the first one first, and its value (§7.3).";
    let example = format!("({}, {})", bits_from_right(&values[5])?, number(&values[6])?);
    examples.define("runs", about, "List Nat × Nat", example);
    rfc.passage("§7.3", "void InverseMoveToFrontTransform", Some("Note that the inverse"))
}

/// §7.1.
fn contexts(rfc: &mut Reading, out: &mut Module) -> Result<()> {
    let mut tables = Vec::new();
    for (name, until) in [("Lut0", "Lut1 :="), ("Lut1", "Lut2 :="), ("Lut2", "The lengths")] {
        let passage = rfc.passage("§7.1", &format!("{name} :="), Some(until))?;
        let bytes = numbers_after(&passage, name)?.into_iter().map(u8::try_from);
        tables.push((name, bytes.collect::<Result<Vec<u8>, _>>()?));
    }
    let checks = rfc.columns("§7.1", &["Table", "Length", "CRC-32"])?;
    ensure!(checks.rows.len() == tables.len(), "{} lookup tables", checks.rows.len());
    for (row, (name, bytes)) in checks.rows.iter().zip(&tables) {
        ensure!(row[0] == *name, "the check value of {} is where that of {name} should be", row[0]);
        hold(name, bytes, number(&row[1])?, number(&row[2])?)?;
        let own = name.to_lowercase();
        out.define(&own, &format!("{name} (§7.1)."), "ByteArray", format!("⟨#{}⟩", list(bytes, 32)));
    }
    let given = rfc.quote("§7.1", &["Given p1 is the last uncompressed byte"])?;
    let formulas = rfc.paragraph("§7.1", "For LSB6:")?;
    ensure!(formulas.lines.len() == 4, "{} formulas", formulas.lines.len());
    let mut names = Vec::new();
    for (line, name) in formulas.lines.iter().zip(["LSB6", "MSB6", "UTF8", "Signed"]) {
        let formula = line
            .trim()
            .strip_prefix(&format!("For {name}:"))
            .with_context(|| format!("`{line}` is not {name}"))?;
        let formula =
            formula.replace("Lut0[p1]", "lut0[p1]").replace("Lut1[p2]", "lut1[p2]").replace("Lut2[", "lut2[");
        let formula = equations(&formula, &["Context ID"])?;
        names.push((name, formula));
    }
    let modes = "The context modes LSB6, MSB6, UTF8, and Signed are denoted by integers {ns}.";
    let modes = numbers(&rfc.says("§7.1", modes)?[0])?;
    ensure!(modes == [0, 1, 2, 3], "the context modes are {modes:?}");
    for (name, formula) in &names {
        out.put(&format!(
            "\n/-- {} -/\n",
            wrapped(&format!("The Context ID for the context mode {name}. {given}."))
        ));
        let own = (*name, "Context_ID");
        out.put(&function_of_bytes(own, &["p1", "p2"], &["lut0", "lut1", "lut2"], formula)?);
    }
    Ok(())
}

/// The numbers after `<name> :=`.
fn numbers_after(text: &str, name: &str) -> Result<Vec<u64>> {
    let list =
        text.trim_start().strip_prefix(&format!("{name} :=")).with_context(|| format!("no `{name} :=`"))?;
    let items = list.split(',').map(str::trim).filter(|item| !item.is_empty());
    items.map(number).collect::<Result<_>>().with_context(|| format!("the numbers of {name}"))
}

/// §8 up to the transformations, and appendix A.
fn words(rfc: &mut Reading, out: &mut Module) -> Result<()> {
    let values = rfc.says(
        "§A",
        "The hexadecimal form of the DICT array is the following, where the length is {n} bytes and the CRC-32 of the byte sequence is {n}.",
    )?;
    let bytes = hexadecimal(rfc)?;
    hold("the dictionary", &bytes, number(&values[0])?, number(&values[1])?)?;
    let bits = numbers_after(&rfc.paragraph("§A", "NDBITS :=")?.text(), "NDBITS")?;

    let between = "The copy length for a static dictionary reference must be between {n} and {n}.";
    let [least, most] = rfc.numbers::<2>("§8", between)?;
    ensure!(
        bits.iter().enumerate().all(|(i, bits)| (*bits > 0) == (least..=most).contains(&(i as u64))),
        "NDBITS has other lengths"
    );
    let parts = "The static dictionary has three parts: * DICT[0..DICTSIZE], an array of bytes * DOFFSET[0..{n}], an array of byte-offset \
                 values for each length * NDBITS[0..{n}], an array of bit-depth values for each length";
    let last = bits.len() as u64 - 1;
    ensure!(
        rfc.numbers::<2>("§8", parts)? == [last, last] && last == most,
        "the longest word is another one"
    );
    // NWORDS, DOFFSET and DICTSIZE: where the words of each length are.
    let counts =
        "NWORDS[length] = 0 (if length < {n}) NWORDS[length] = (1 << NDBITS[length]) (if length >= {n})";
    ensure!(rfc.numbers::<2>("§8", counts)? == [least, least], "NWORDS is said for other lengths");
    let offsets = "DOFFSET[0] = 0 DOFFSET[length + 1] = DOFFSET[length] + length * NWORDS[length] DICTSIZE = DOFFSET[{n}] + {n} * NWORDS[{n}]";
    ensure!(rfc.numbers::<3>("§8", offsets)? == [last; 3], "DICTSIZE is not after the last words");
    rfc.says("§8", "offset(length, index) = DOFFSET[length] + index * length")?;
    let mut offsets = vec![0];
    for (length, bits) in bits.iter().enumerate() {
        offsets.push(offsets[length] + if (length as u64) < least { 0 } else { length << bits });
    }
    ensure!(offsets.last() == Some(&bytes.len()), "NDBITS is not that of the dictionary");

    let about = "NDBITS: \"an array of bit-depth values for each length\" (§8, appendix A). NWORDS is \"0 (if length < 4)\", and \"(1 << \
                 NDBITS[length]) (if length >= 4)\".";
    out.define("sizeBits", about, "Array Nat", format!("#{}", list(&bits, 25)));
    let mut trees = Vec::new();
    for (length, bits) in bits.iter().enumerate() {
        if *bits == 0 {
            trees.push(".leaf 0".to_string());
            continue;
        }
        let words = lean::packed(&bytes[offsets[length]..offsets[length + 1]], length);
        let about = format!("The {} words of {length} bytes.", 1u64 << bits);
        out.define(&format!("words{length}"), &about, "Packed", format!("\n  {words}"));
        trees.push(format!("words{length}"));
    }
    out.define("words", "DICT: the words of each length.", "Array Packed", format!("#{}", list(&trees, 12)));
    Ok(())
}

/// The lines of appendix A that are hexadecimal digits.
fn hexadecimal(rfc: &mut Reading) -> Result<Vec<u8>> {
    let text = rfc.digits("§A")?;
    ensure!(text.len().is_multiple_of(2), "half a byte");
    text.as_bytes().chunks(2).map(|pair| Ok(u8::from_str_radix(std::str::from_utf8(pair)?, 16)?)).collect()
}

/// A transformation: a prefix, the number of an elementary one, and a suffix.
#[derive(Debug, PartialEq, Eq)]
struct Transform {
    prefix: Vec<u8>,
    elementary: usize,
    suffix: Vec<u8>,
}

/// The rest of §8, and appendix B. Gives the two functions in C.
fn transformations(rfc: &mut Reading, out: &mut Module) -> Result<String> {
    let again = rfc.quote("§B", &["The string literals are in C format"])?;
    let values = "The value for the transforms are {n} for Identity, {n} for FermentFirst, {n} for FermentAll, {n} to {n} for OmitFirst1 \
                  to OmitFirst9, and {n} to {n} for OmitLast1 to OmitLast9.";
    let place = |name: &str| ELEMENTARY.iter().position(|known| *known == name).unwrap_or(usize::MAX) as u64;
    let own =
        ["Identity", "FermentFirst", "FermentAll", "OmitFirst1", "OmitFirst9", "OmitLast1", "OmitLast9"]
            .map(place);
    ensure!(rfc.numbers::<7>("§B", values)? == own, "the elementary transformations have other values");
    let [length, check] =
        rfc.numbers::<2>("§B", "The length of that sequence is {n} bytes, and the CRC-32 is {n}.")?;
    let table = rfc.columns("§B", &["ID", "Prefix", "Transform", "Suffix"])?;
    let mut found = Vec::new();
    for (i, row) in table.rows.iter().enumerate() {
        ensure!(number(&row[0])? == i as u64, "the row {} is where {i} should be", row[0]);
        let elementary = ELEMENTARY.iter().position(|known| *known == row[2]);
        let elementary = elementary.with_context(|| format!("no elementary transformation `{}`", row[2]))?;
        found.push(Transform { prefix: literal(&row[1])?, elementary, suffix: literal(&row[3])? });
    }
    let sequence: Vec<u8> = found
        .iter()
        .flat_map(|t| {
            [&t.prefix[..], &[0, u8::try_from(t.elementary).unwrap_or(u8::MAX)], &t.suffix, &[0]].concat()
        })
        .collect();
    hold("the list of transformations", &sequence, length, check)?;

    let [count] = rfc.numbers::<1>("§8", "Each static dictionary word has {n} different forms")?;
    let word = "word_id = distance - (max allowed distance + 1) index = word_id % NWORDS[length] base_word = \
                DICT[offset(length, index)..offset(length, index+1)-1] transform_id = word_id >> NDBITS[length]";
    rfc.says("§8", word)?;
    let [last, shortest, longest] = rfc.numbers::<3>(
        "§8",
        "If transform_id is greater than {n}, or the length is smaller than {n} or greater than {n},",
    )?;
    ensure!(
        found.len() as u64 == count && count == last + 1 && [shortest, longest] == [4, 24],
        "{} transformations, and not {count}, of words with {shortest} to {longest} bytes",
        found.len()
    );
    rfc.says("§8", "transform_i(word) = prefix_i + T_i(word) + suffix_i")?;
    let all = "Each T_i is one of the following {n} elementary transforms: Identity, FermentFirst, FermentAll, OmitFirst1, ..., OmitFirst9, \
               OmitLast1, ..., OmitLast9";
    ensure!(
        rfc.numbers::<1>("§8", all)? == [ELEMENTARY.len() as u64],
        "another number of elementary transformations"
    );
    rfc.says("§8", "Identity(word) = word")?;
    rfc.leave("§8", "FermentFirst(word) = see below", "the code below says it")?;
    rfc.leave("§8", "FermentAll(word) = see below", "the code below says it")?;
    for sentence in [
        "OmitFirstk(word) = the last (length(word) - k) bytes of word, or empty string if length(word) < k",
        "OmitLastk(word) = the first (length(word) - k) bytes of word, or empty string if length(word) < k",
    ] {
        rfc.says("§8", sentence)?;
    }
    let ferment = rfc.passage("§8", "int Ferment(", Some("Appendix B contains"))?;
    let mut written = rfc.quote("§8", &["Appendix B contains the list"])?;
    rfc.says(
        "§8",
        "Note that the OmitFirst8 elementary transform is not used in the list of transformations.",
    )?;
    ensure!(!found.iter().any(|t| ELEMENTARY[t.elementary] == "OmitFirst8"), "OmitFirst8 is used");
    written = format!("{written} {}", rfc.quote("§8", &["The strings in Appendix B"])?);
    // How much longer a word can be, and the room that this says.
    let [more] = rfc.numbers::<1>(
        "§8",
        "The maximum number of additional bytes that a transform may add to a base word is {n}.",
    )?;
    let [largest, room] = rfc.numbers::<2>(
        "§8",
        "Since the largest base word is {n} bytes long, a buffer of {n} bytes is sufficient to store any transformed words (counting a \
         terminating zero byte).",
    )?;
    let own = found.iter().map(|t| t.prefix.len() + t.suffix.len()).max().unwrap_or(0) as u64;
    ensure!(
        own == more && largest == longest && room == largest + more + 1,
        "a transformation adds {own} bytes at most, and not {more}"
    );

    let shown =
        |t: &Transform| format!("({}, {}, {})", list(&t.prefix, 24), t.elementary, list(&t.suffix, 24));
    let about = "Each transformation: its prefix, the elementary one, and its suffix. \"The value for the transforms are 0 for Identity, 1 \
                 for FermentFirst, 2 for FermentAll, 3 to 11 for OmitFirst1 to OmitFirst9, and 12 to 20 for OmitLast1 to OmitLast9\" \
                 (appendix B).";
    let all: Vec<String> = found.iter().map(shown).collect();
    out.define(
        "transforms",
        &format!("{about} {written}. {again}."),
        "Array (List UInt8 × Nat × List UInt8)",
        format!("#{}", list(&all, 1)),
    );
    Ok(ferment)
}

/// The numbers of block types and prefix trees, in the order in which a header has them (§9.2), and the words behind each. Between
/// them stand the parameters of distances and the context modes.
const COUNTS: [(&str, &str); 5] = [
    (
        "NBLTYPESL",
        "number of literal block types, encoded with the following variable-length code (as it appears in the compressed data, where the bits are parsed from right to left, so {w} has the value {n}):",
    ),
    (
        "NBLTYPESI",
        "number of insert-and-copy block types, encoded with the same variable-length code as above",
    ),
    ("NBLTYPESD", "number of distance block types, encoded with the same variable-length code as above"),
    ("NTREESL", "number of literal prefix trees, encoded with the same variable-length code as NBLTYPESL"),
    ("NTREESD", "number of distance prefix trees, encoded with the same variable-length code as NBLTYPESD"),
];

/// §9.1 and §9.2: the header of a stream, and that of a meta-block with its fields in their order.
fn headers(rfc: &mut Reading, out: &mut Module, examples: &mut Module) -> Result<()> {
    let head = ["Value", "Bit Pattern"];
    let own =
        rfc.numbers::<4>("§9.1", "{n}..{n} bits: WBITS, a value in the range {n}..{n}, encoded with")?;
    let windows = rfc.columns("§9.1", &head)?;
    let values: Vec<u64> = windows.rows.iter().map(|row| number(&row[0])).collect::<Result<_>>()?;
    let widths: Vec<u64> = windows.rows.iter().map(|row| row[1].len() as u64).collect();
    ensure!(
        values == (own[2]..=own[3]).collect::<Vec<_>>()
            && widths.iter().min() == Some(&own[0])
            && widths.iter().max() == Some(&own[1]),
        "WBITS has the values {values:?} in {widths:?} bits"
    );
    let about = "The \"variable-length code\" of WBITS, \"as it appears in the compressed data, where the bits are parsed from right to \
                 left\": each value with its bits, the first one first (§9.1).";
    out.define("windowBits", about, "List (Nat × List Nat)", patterns(&windows.rows)?);
    let pattern = rfc.says("§9.1", "Note that bit pattern {w} is invalid and must not be used.")?.remove(0);
    let about = "The \"bit pattern 0010001 is invalid and must not be used\", the first bit first (§9.1).";
    out.define("invalidWindow", about, "List Nat", bits_from_right(&pattern)?);
    let size = equations(&rfc.paragraph("§9.1", "window size =")?.text(), &["window size"])?;
    out.put("\n/-- \"window size = (1 << WBITS) - 16\" (§9.1). -/\n");
    out.put(&function_of("windowSize", "window_size", &["WBITS"], &size)?);

    let is_bit = |rfc: &mut Reading, name: &str| -> Result<()> {
        ensure!(rfc.numbers::<1>("§9.2", &format!("{{n}} bit: {name},"))? == [1], "{name} has not one bit");
        Ok(())
    };
    let width = |rfc: &mut Reading, out: &mut Module, own: &str, name: &str, sentence: &str| -> Result<()> {
        let [bits] = rfc.numbers::<1>("§9.2", sentence)?;
        out.define(own, &format!("How many bits this field has: {name} (§9.2)."), "Nat", bits);
        Ok(())
    };
    // A length less one, in so many bits for each nibble or byte. The last of them is not 0 if there are more than so many.
    let length = |rfc: &mut Reading, out: &mut Module, own: &str, of: &str, one: &str| -> Result<()> {
        let [bits, less] = rfc.numbers::<2>("§9.2", &format!("{of} * {{n}} bits: {own} - {{n}},"))?;
        let sentence = format!("(if {of} is greater than {{n}}, and the last {one} is all zeros,");
        let [least] = rfc.numbers::<1>("§9.2", &sentence)?;
        ensure!(less == 1, "{own} is {less} less");
        let about = format!(
            "{own}, by {one}s: how many bits each has, and how many there can be without a look at the last one (§9.2)."
        );
        out.define(own, &about, "Nat × Nat", format!("({bits}, {least})"));
        Ok(())
    };
    is_bit(rfc, "ISLAST")?;
    is_bit(rfc, "ISLASTEMPTY")?;
    let sentence = "{n} bits: MNIBBLES, number of nibbles to represent the uncompressed length, encoded with the following fixed-length code:";
    width(rfc, out, "MNIBBLES", "MNIBBLES", sentence)?;
    let nibbles = rfc.columns("§9.2", &head)?;
    let mut found: Vec<(u64, u64)> = Vec::new();
    for row in &nibbles.rows {
        ensure!(row[1].len() == 2, "`{}` has not two bits", row[1]);
        found.push((u64::from_str_radix(&row[1], 2)?, number(&row[0])?));
    }
    ensure!(found.is_sorted_by_key(|(_, value)| *value), "the values of MNIBBLES are not in their order");
    found.sort_unstable();
    ensure!(found.iter().map(|(bits, _)| *bits).eq(0..4), "MNIBBLES has not each pattern once");
    let values: Vec<u64> = found.iter().map(|(_, value)| *value).collect();
    let about = "The \"fixed-length code\" of MNIBBLES by the number in its two bits (§9.2).";
    out.define("nibbles", about, "Array Nat", format!("#{}", list(&values, 4)));
    is_bit(rfc, "reserved")?;
    let sentence = "{n} bits: MSKIPBYTES, number of bytes to represent metadata length";
    width(rfc, out, "MSKIPBYTES", "MSKIPBYTES", sentence)?;
    length(rfc, out, "MSKIPLEN", "MSKIPBYTES", "byte")?;
    let fill =
        rfc.numbers::<2>("§9.2", "{n}..{n} bits: fill bits until the next byte boundary, must be all zeros")?;
    ensure!(fill == [0, 7], "{fill:?} bits fill a byte");
    length(rfc, out, "MLEN", "MNIBBLES", "nibble")?;
    is_bit(rfc, "ISUNCOMPRESSED")?;

    let mut widths: Vec<u64> = Vec::new();
    for (i, (name, behind)) in COUNTS.iter().enumerate() {
        let values = rfc.says("§9.2", &format!("{{n}}..{{n}} bits: {name}, {behind}"))?;
        if i == 0 {
            // A row such as `5..8  xx0101`: an x is a bit of what is added to the first value.
            let rows = rfc.columns("§9.2", &head)?.rows;
            widths = rows.iter().map(|row| row[1].len() as u64).collect();
            let (mut next, mut shown) = (1, Vec::new());
            for row in &rows {
                let (first, last) = range(&row[0])?;
                let own = row[1].trim_start_matches('x');
                let more = row[1].len() - own.len();
                ensure!(
                    (first, last) == (next, next + (1 << more) - 1),
                    "`{}` does not follow {next}",
                    row[0]
                );
                next = last + 1;
                shown.push(format!("({first}, {more}, {})", bits_from_right(own)?));
            }
            ensure!(next == 257, "the last number is {}", next - 1);
            let about = "The \"variable-length code\" of the numbers of block types and prefix trees: the first number of each row, how many \
                         bits say how much more, and the bits before them, the first one first (§9.2).";
            out.define("counts", about, "List (Nat × Nat × List Nat)", list(&shown, 3));
            let about = "The bits of a number of block types or prefix trees in the example, the first one first, and its value (§9.2).";
            let example = format!("({}, {})", bits_from_right(&values[2])?, number(&values[3])?);
            examples.define("count", about, "List Nat × Nat", example);
        }
        let own = (number(&values[0])?, number(&values[1])?);
        ensure!(
            widths.iter().min() == Some(&own.0) && widths.iter().max() == Some(&own.1),
            "{name} has {own:?} bits"
        );
        if *name == "NBLTYPESD" {
            let sentence = "{n} bits: NPOSTFIX, parameter used in the distance coding";
            width(rfc, out, "NPOSTFIX", "NPOSTFIX", sentence)?;
            let sentence = "{n} bits: four most significant bits of NDIRECT,";
            width(rfc, out, "NDIRECT", "NDIRECT without what NPOSTFIX adds to it", sentence)?;
            let sentence = "NBLTYPESL * {n} bits: context mode for each literal block type";
            width(rfc, out, "CMODE", "the context mode of a literal block type", sentence)?;
        }
    }
    Ok(())
}

/// The functions in C, and the two steps of §3.2, which are those of RFC 1951 §3.2.2.
fn code(rfc: &mut Reading, steps: &Source, [transform, ferment]: [&str; 2], out: &mut Module) -> Result<()> {
    let about = |name: &str| {
        Some(match name {
            "step2" => "Step 2: \"Find the numerical value of the smallest code for each code length\" (§3.2).",
            "step3" => "Step 3: \"Assign numerical values to all codes, using consecutive values for all codes of the same length with the \
                        base values determined at step 2\" (§3.2).",
            "InverseMoveToFrontTransform" => "\"We define the inverse move-to-front transform used in this specification by the following \
                                              C language function\" (§7.3).",
            "Ferment" => "What the two functions below do at a place of a word, and how many bytes it is (§8).",
            "FermentFirst" | "FermentAll" => "\"We define the FermentFirst and FermentAll transforms used in this specification by the \
                                              following C language functions\" (§8).",
            "BrotliCompressTrivial" => "\"a very simple algorithm that produces a valid brotli stream representing an arbitrary sequence of \
                                        uncompressed bytes\" (§11.1).",
            "CRC32" => "\"we define the CRC-32 check value of a byte sequence with the following C language function\" (appendix C).",
            _ => return None,
        }
        .to_string())
    };
    out.put(&steps.lean(&[], about)?);
    // An index is a byte, so it is 0 after 255 steps at most.
    let bound = Bound { function: "InverseMoveToFrontTransform", most: "256" };
    out.put(&Source::read(transform)?.lean(&[bound], about)?);
    // `Ferment` gives 1, 2 or 3, so `i` grows.
    let bound = Bound { function: "FermentAll", most: "word_len" };
    out.put(&Source::read(ferment)?.lean(&[bound], about)?);
    let bound = Bound { function: "BrotliCompressTrivial", most: "u.size" };
    let trivial = rfc.passage("§11.1", "string BrotliCompressTrivial", Some("Note that this simple"))?;
    out.put(&Source::read(&trivial)?.lean(&[bound], about)?);
    out.put(&Source::read(&rfc.passage("§C", "uint32_t CRC32", None)?)?.lean(&[], about)?);
    let size = rfc.paragraph("§12", "S(N) =")?.text().replace("S(N)", "S");
    out.put("\n/-- \"an output buffer of S(N) = N + (3 * (N >> 16) + 5) bytes is sufficient to hold a valid compressed brotli stream\" (§12). \
             -/\n");
    out.put(&function_of("S", "S", &["N"], &equations(&size, &[])?)?);
    Ok(())
}

/// §1.5 and §1.5.1: how numbers are stored, and elements packed.
pub fn elements(rfc: &mut Reading, out: &mut Module) -> Result<()> {
    let stored = conventions(rfc, "§1.5", false)?;
    let about = "Two bytes, and the number that they are stored for (§1.5).";
    out.define("stored", about, "List UInt8 × Nat", stored);
    // Integers with their numbers of bits, and prefix codes.
    let sentence = "As an example, consider packing the following data elements into a sequence of {n} bytes: {n}-bit integer value {n}, {n}-bit integer value {n}, prefix code {w}, prefix code {w}, \
                    {n}-bit integer value {n}.";
    // RFC 9841 says the lengths of the prefix codes, too, and writes `b'110`.
    let longer = sentence.replace(
        "prefix code {w}, prefix code {w}, ",
        "{n}-bit prefix code b'{w} {n}-bit prefix code b'{w} and ",
    );
    let mut values = rfc.says("§1.5.1", sentence).or_else(|_| rfc.says("§1.5.1", &longer))?;
    if values.len() == 11 {
        for i in [5, 6] {
            let bits = number(&values.remove(i))?;
            ensure!(
                values[i].trim_end_matches(',').len() as u64 == bits,
                "the prefix code {} has not {bits} bits",
                values[i]
            );
        }
    }
    let code = |i: usize| values[i].trim_end_matches(',');
    let integer = |i: usize| -> Result<(u64, u64)> { Ok((number(&values[i])?, number(&values[i + 1])?)) };
    let (first, second, last) = (integer(1)?, integer(3)?, integer(7)?);
    let drawn = rfc.bits("§1.5.1")?;
    let mut bytes = drawn.values()?;
    bytes.reverse();
    let names: Vec<String> = (0..bytes.len()).rev().map(|i| format!("byte {i}")).collect();
    ensure!(
        bytes.len() as u64 == number(&values[0])?
            && drawn.above.len() == 1
            && drawn.above[0].split_whitespace().eq(names.join(" ").split(' ')),
        "{} bytes are drawn below {:?}",
        bytes.len(),
        drawn.above
    );
    // Below its last bit each element has an arrow. They are packed from right to left, so the first one is the last.
    let elements = [
        (first.0, format!("integer value {}", first.1)),
        (second.0, format!("integer value {}", second.1)),
        (code(5).len() as u64, format!("prefix code {}", code(5))),
        (code(6).len() as u64, format!("prefix code {}", code(6))),
        (last.0, format!("integer value {}", last.1)),
    ];
    let all: u64 = elements.iter().map(|(bits, _)| bits).sum();
    ensure!(all == 8 * bytes.len() as u64, "the elements have {all} bits");
    let mut at = 0;
    let mut expected = Vec::new();
    for (bits, what) in &elements {
        at += bits;
        // The bit with the number `at - 1` from the right, where a line stands between two bytes.
        let place = 9 * bytes.len() as u64 - (at - 1) - (at - 1) / 8 - 1;
        expected.push((usize::try_from(place)?, what.clone()));
    }
    expected.reverse();
    let arrows = drawn.arrows()?;
    ensure!(arrows == expected, "the arrows are {arrows:?}, and not {expected:?}");
    out.define("packed", "The bytes of the example (§1.5.1).", "List UInt8", list(&bytes, 8));
    let integers = [first, second, last].map(|(bits, value)| [bits, value]);
    let about = "Its integer values, each with its number of bits: two before the prefix codes, and one after them (§1.5.1).";
    out.define("integers", about, "List (Nat × Nat)", list(&tuples(&integers), 8));
    let codes = [bits(code(5))?, bits(code(6))?];
    out.define("prefixCodes", "Its prefix codes (§1.5.1).", "List (List Nat)", list(&codes, 8));
    Ok(())
}

/// §13: "The "HTTP Content Coding Registry" has been updated with the registration below".
fn registration(rfc: &mut Reading, out: &mut Module) -> Result<()> {
    let table = rfc.boxed("§13", &["Name", "Description", "Reference"])?;
    let [row] = &table.rows[..] else { bail!("{} registrations", table.rows.len()) };
    ensure!(
        row[1] == "Brotli Compressed Data Format" && row[2] == "RFC 7932",
        "{row:?} is another registration"
    );
    out.define(
        "coding",
        "The name of the content coding of HTTP (§13).",
        "String",
        format!("\"{}\"", row[0]),
    );
    Ok(())
}

/// The bits of a code "as it appears in the compressed data, where the bits are parsed from right to left", the first one first.
fn bits_from_right(code: &str) -> Result<String> {
    bits(&code.chars().rev().collect::<String>())
}

/// A string literal "in C format, with respect to the use of backslash escape characters".
fn literal(text: &str) -> Result<Vec<u8>> {
    let inside = text.strip_prefix('"').and_then(|text| text.strip_suffix('"'));
    let mut characters = inside.with_context(|| format!("`{text}` is no string"))?.chars();
    let mut bytes = Vec::new();
    while let Some(first) = characters.next() {
        bytes.push(match first {
            '"' => bail!("a string that ends in `{text}`"),
            '\\' => match characters.next().context("a string without an end")? {
                '"' => b'"',
                'n' => b'\n',
                't' => b'\t',
                'x' => {
                    let digits: String = characters.by_ref().take(2).collect();
                    ensure!(digits.len() == 2, "an escape without its digits");
                    u8::from_str_radix(&digits, 16)?
                }
                escape => bail!("the escape `\\{escape}`"),
            },
            _ => u8::try_from(first)
                .ok()
                .filter(u8::is_ascii)
                .with_context(|| format!("`{first}` in a string"))?,
        });
    }
    Ok(bytes)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 062 FR10: the strings are read as C has them.
    #[test]
    fn strings_are_in_c_format() {
        let read = |text: &str| literal(text).ok();
        assert_eq!(read("\"\\xc2\\xa0\""), Some(vec![0xc2, 0xa0]));
        assert_eq!(read("\"\\\">\""), Some(b"\">".to_vec()));
        assert_eq!(read("\"\\n\\t\""), Some(b"\n\t".to_vec()));
        assert_eq!(read("\"\""), Some(vec![]));
        for wrong in ["\"a", "a\"", "\"\\q\"", "\"\\x1\"", "\"a\"b\"", "\"\\\""] {
            assert!(read(wrong).is_none(), "{wrong}");
        }
    }

    /// spec 062 FR10: bytes are held to a length and a check value.
    #[test]
    fn tables_are_held_to_the_text() {
        assert_eq!(crc32(b"123456789"), 0xcbf4_3926);
        assert!(hold("it", b"123456789", 9, 0xcbf4_3926).is_ok());
        assert!(
            hold("it", b"123456780", 9, 0xcbf4_3926).is_err()
                && hold("it", b"123456789", 8, 0xcbf4_3926).is_err()
        );
    }

    /// spec 062 FR10: numbers are read after their name, and bits from the last one to the first.
    #[test]
    fn lists_and_patterns() {
        assert_eq!(
            numbers_after("   NDBITS :=  0,  0,\n                 7,  6", "NDBITS").unwrap(),
            [0, 0, 7, 6]
        );
        assert!(
            numbers_after("Lut0 := 1", "Lut1").is_err() && numbers_after("Lut0 := 1, x", "Lut0").is_err()
        );
        let row = |value: &str, bits: &str| vec![value.to_string(), bits.to_string()];
        assert_eq!(
            patterns(&[row("1", "0111"), row("3", "10")]).unwrap(),
            "[(1, [1, 1, 1, 0]), (3, [0, 1])]"
        );
        assert!(patterns(&[row("1", "01x")]).is_err());
    }
}
