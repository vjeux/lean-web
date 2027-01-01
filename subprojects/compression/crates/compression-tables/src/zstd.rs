//! RFC 8878, for what it says formally (spec 062 FR1, FR11): the fields of frames (§3.1.1.1, §3.1.2), blocks (§3.1.1.2), literals
//! (§3.1.1.3.1) and sequences (§3.1.1.3.2), the codes of lengths and the default distributions, what describes a table (§4.1.1) and a
//! tree (§4.2.1), and dictionaries (§5). The decoding tables of appendix A, and the other examples, are for the tests.

use std::collections::BTreeMap;

use anyhow::{Context as _, Result, bail, ensure};
use rfc_text::c::{Expr, equations, function_of};
use rfc_text::phrases::number;
use rfc_text::reading::Reading;
use rfc_text::tables::Boxed;

use crate::lean::{Module, bits, field, list, tuples};
use crate::ranges::{hundredths, range};
use crate::reasons::*;

/// The Lean files, by their names in the directory.
pub fn files(rfc: &mut Reading) -> Result<Vec<(String, String)>> {
    let about = "The fields, codes and distributions of RFC 8878.";
    let mut tables = Module::new("Zstd", "Tables", "8878", about).import("Compression.Fields");
    let about = "The examples of RFC 8878 (§3.1.1.5, §4.1.1, §4.2, appendix A), with their corrections.";
    let mut examples = Module::new("Zstd", "Examples", "8878", about);
    let (magic, reserved) = frames(rfc, &mut tables)?;
    blocks(rfc, &mut tables)?;
    literals(rfc, &mut tables)?;
    sequences(rfc, &mut tables)?;
    offsets(rfc, &mut tables, &mut examples)?;
    distributions(rfc, &mut tables, &mut examples)?;
    trees(rfc, &mut tables, &mut examples)?;
    dictionaries(rfc, &mut tables, reserved)?;
    registrations(rfc, &mut tables, magic)?;
    left_out(rfc)?;
    Ok(vec![tables.file(), examples.file()])
}

/// What the text says and the library does not.
fn left_out(rfc: &mut Reading) -> Result<()> {
    let all: &[(&str, &str, &[&str])] = &[
        ("§1", PURPOSE, &["Zstandard, or \"zstd\""]),
        ("§1", INTRODUCES, &["Also, to enable the transport"]),
        ("§2", INTRODUCES, &["Some terms used elsewhere"]),
        (
            "§2",
            NAMES,
            &[
                "uncompressed: Describes",
                "compressed: Describes",
                "The original input has thus",
                "decompressed: Describes",
                "When this is successful",
                "encode: The process",
                "decode: The reverse",
            ],
        ),
        ("§2", DRAWN, &["The naming convention for identifiers", "Identifiers inside square brackets"]),
        ("§3", INTRODUCES, &["This section describes the Zstandard algorithm."]),
        (
            "§3",
            AUDIENCE,
            &["The text of the specification assumes", "This specification is intended for use"],
        ),
        ("§3", PURPOSE, &["The data format defined by this"]),
        ("§3", REFERS, &["The Zstandard format is supported by"]),
        ("§3.1.1", INTRODUCES, &["The structure of a single Zstandard frame"]),
        ("§3.1.1", REASONS, &["The magic number was selected", "It avoids trivial patterns"]),
        ("§3.1.1.1", INTRODUCES, &["The structure of Frame_Header"]),
        ("§3.1.1.1.1.5", REFERS, &["See the description of Content_Checksum"]),
        ("§3.1.1.1.2", INTRODUCES, &["It is described by the following formulas:"]),
        ("§3.1.1.1.2", REASONS, &["In general, larger Window_Size"]),
        ("§3.1.1.2", INTRODUCES, &["The structure of a block is", "It contains three fields:"]),
        ("§3.1.1.2.2", INTRODUCES, &["There are four block types:"]),
        ("§3.1.1.3", INTRODUCES, &["To decode a compressed block, the following"]),
        ("§3.1.1.3.2", REFERS, &["This is described in more detail"]),
        ("§3.1.1.3.2.1", INTRODUCES, &["This header consists of two items:"]),
        ("§3.1.1.3.2.1.1", REFERS, &["This is described in more detail"]),
        (
            "§3.1.1.3.2.1.2",
            REFERS,
            &[
                "For more explanation on FSE",
                "Some FSE primitives are also used.",
                "For more details on the operation",
                "The description of the codes for how",
                "See Section 4.1 for details",
            ],
        ),
        ("§3.1.1.3.2.2", REFERS, &["For details on how to convert"]),
        ("§3.1.1.4", REFERS, &["See Section 3.1.1.5 for how"]),
        ("§3.1.1.5", EXAMPLE, &["The following table shows"]),
        ("§3.1.2", INTRODUCES, &["The fields are:"]),
        ("§3.1.2", PURPOSE, &["Skippable frames defined in this", "This specification does not detail"]),
        ("§4.1", REFERS, &["For additional details on FSE"]),
        ("§4.1.1", INTRODUCES, &["This is achieved through the scheme"]),
        ("§4.1.1", REFERS, &["See Appendix A for the results"]),
        ("§4.2.1", NAMES, &["Given an alphabet with known"]),
        (
            "§4.2.1",
            EXAMPLE,
            &[
                "For example, presume the following",
                "(The longest elements are those",
                "Value 5 will not be listed",
                "Values from 0 to 4 will be",
                "It gives the following series",
            ],
        ),
        ("§4.2.1", INTRODUCES, &["The pseudocode to determine Weight is:"]),
        ("§4.2.1.2", REFERS, &["For more details, see Section 4.1.1.", "For more details on these FSE"]),
        ("§4.2.1.3", INTRODUCES, &["It is possible to transform weights"]),
        ("§4.2.1.3", EXAMPLE, &["For example, assume the following", "Sorting by weight and then"]),
        ("§4.2.2", EXAMPLE, &["Here is an alternative representation"]),
        ("§5", INTRODUCES, &["The general format is:"]),
        ("§5", REFERS, &["See the relevant FSE and Huffman"]),
        (
            "§6",
            FUTURE,
            &["Provisioning for use of", "See, for example, [DICT-SEC].", "The likely outcome will be"],
        ),
        ("§7", INTRODUCES, &["IANA has updated two"]),
        ("§7.1", INTRODUCES, &["IANA has added the following"]),
        ("§7.2", INTRODUCES, &["IANA has added the following"]),
        ("§8", FUTURE, &["We expect such topics to be"]),
        (
            "§A",
            EXAMPLE,
            &[
                "This appendix contains FSE",
                "The tables have been constructed",
                "The tables here can be used",
            ],
        ),
    ];
    for (section, why, beginnings) in all {
        rfc.skip(section, why, beginnings)?;
    }
    rfc.skip_section("§B", HISTORY)
}

/// `7-3`, `2`, `bit 0` or `bits 3-23` as a field.
fn bits_of(text: &str) -> Result<String> {
    let (a, b) = range(text.trim_start_matches("bits").trim_start_matches("bit").trim())?;
    Ok(field(a.min(b), a.max(b)))
}

/// `4 bytes`, `2-14 bytes`, `0-1 byte`.
fn bytes_of(text: &str) -> Result<(u64, u64)> {
    range(text.trim_end_matches("bytes").trim_end_matches("byte"))
}

/// The table in a box whose first row is this one, and which has this name below it.
fn named(rfc: &mut Reading, section: &str, head: &[&str], title: &str) -> Result<Boxed> {
    let table = rfc.boxed(section, head)?;
    rfc.leave(section, title, "the name of a table")?;
    Ok(table)
}

/// The values of rows that have these names, in this order.
fn rows<'a>(table: &'a Boxed, names: &[&str]) -> Result<Vec<&'a str>> {
    let all: Vec<&Vec<String>> = std::iter::once(&table.head).chain(&table.rows).collect();
    ensure!(
        all.iter().map(|row| row[0].as_str()).eq(names.iter().copied()),
        "the rows are {all:?}, and not {names:?}"
    );
    Ok(all.into_iter().map(|row| row[1].as_str()).collect())
}

/// §3.1.1, §3.1.1.1 and §3.1.2. Gives the magic number, and which identifiers of dictionaries are reserved.
fn frames(rfc: &mut Reading, out: &mut Module) -> Result<(u64, (u64, u64))> {
    let names = ["Magic_Number", "Frame_Header", "Data_Block", "[More Data_Blocks]", "[Content_Checksum]"];
    let frame = named(
        rfc,
        "§3.1.1",
        &["Magic_Number", "4 bytes"],
        "Table 1: The Structure of a Single Zstandard Frame",
    )?;
    let sizes = rows(&frame, &names)?;
    let (magic, header_, checksum) = (bytes_of(sizes[0])?, bytes_of(sizes[1])?, bytes_of(sizes[4])?);
    ensure!(
        sizes[2] == "n bytes" && sizes[3].is_empty() && magic.0 == magic.1 && checksum.0 == checksum.1,
        "{sizes:?}"
    );
    let own = rfc.numbers::<2>("§3.1.1", "Magic_Number: {n} bytes, little-endian format. Value: {n}.")?;
    ensure!(
        own[0] == magic.0,
        "Magic_Number has {} bytes in the table and {} in the sentence",
        magic.0,
        own[0]
    );
    out.define("magicBytes", "How many bytes Magic_Number has (§3.1.1).", "Nat", magic.0);
    out.define("Magic_Number", "That of a Zstandard frame (§3.1.1).", "Nat", format!("0x{:X}", own[1]));
    out.define("checksumBytes", "How many bytes Content_Checksum has (§3.1.1).", "Nat", checksum.0);
    let number_of_frames = own[1];

    let own = rfc.numbers::<2>("§3.1.1", "Frame_Header: {n} to {n} bytes, detailed in Section 3.1.1.1.")?;
    let again = "The frame header has a variable size, with a minimum of {n} bytes up to a maximum of {n} bytes depending on optional \
                 parameters.";
    let again = rfc.numbers::<2>("§3.1.1.1", again)?;
    let names = ["Frame_Header_Descriptor", "[Window_Descriptor]", "[Dictionary_ID]", "[Frame_Content_Size]"];
    let header = named(
        rfc,
        "§3.1.1.1",
        &["Frame_Header_Descriptor", "1 byte"],
        "Table 2: The Structure of Frame_Header",
    )?;
    let sizes: Vec<_> = rows(&header, &names)?.into_iter().map(bytes_of).collect::<Result<_>>()?;
    // The largest ones together are the largest header, and the smallest is a descriptor with one other byte.
    let most: u64 = sizes.iter().map(|(_, most)| most).sum();
    ensure!(
        own == [2, most] && header_ == (2, most) && again == own,
        "a header has {own:?} bytes, and its parts {most} at most"
    );
    ensure!(
        sizes[1..].iter().all(|(least, _)| *least == 0) && sizes[0] == (1, 1),
        "the parts of a header are {sizes:?}, and only the first one is always there"
    );

    let title = "Table 3: The Frame_Header_Descriptor";
    let descriptor = named(rfc, "§3.1.1.1.1", &["Bit Number", "Field Name"], title)?;
    ensure!(descriptor.rows.len() == 6, "{} fields", descriptor.rows.len());
    for (row, (name, own)) in descriptor.rows.iter().zip([
        ("Frame_Content_Size_Flag", "Frame_Content_Size_Flag"),
        ("Single_Segment_Flag", "Single_Segment_Flag"),
        ("(unused)", "unused"),
        ("(reserved)", "reserved"),
        ("Content_Checksum_Flag", "Content_Checksum_Flag"),
        ("Dictionary_ID_Flag", "Dictionary_ID_Flag"),
    ]) {
        ensure!(row[1] == name, "`{}` is where `{name}` should be", row[1]);
        out.define(
            own,
            &format!("{name}, in Frame_Header_Descriptor (§3.1.1.1.1)."),
            "Field",
            bits_of(&row[0])?,
        );
    }

    // What each of two flags is by a formula is the field that the table has.
    let [count, shift] = rfc.numbers::<2>(
        "§3.1.1.1.1.1",
        "This is a {n}-bit flag (equivalent to Frame_Header_Descriptor right-shifted {n} bits) specifying whether Frame_Content_Size (the \
         decompressed data size) is provided within the header.",
    )?;
    let [count2, mask] = rfc.numbers::<2>(
        "§3.1.1.1.1.6",
        "This is a {n}-bit flag (= Frame_Header_Descriptor & {n}) indicating whether a dictionary ID is provided within the header.",
    )?;
    ensure!(
        descriptor.rows[0][0] == format!("{}-{shift}", shift + count - 1)
            && descriptor.rows[5][0] == format!("{}-0", count2 - 1)
            && mask == (1 << count2) - 1,
        "the flags are other fields than those of table 3"
    );

    // Tables of a flag: the values in the first row, and the sizes in the second.
    let title = "Table 4: Frame_Content_Size_Flag Provides FCS_Field_Size";
    let content = named(rfc, "§3.1.1.1.1.1", &["Frame_Content_Size_Flag", "0", "1", "2", "3"], title)?;
    let [row] = &content.rows[..] else { bail!("several rows for a flag") };
    ensure!(row[0] == "FCS_Field_Size" && row[1] == "0 or 1", "{row:?}");
    let sentence = "When Frame_Content_Size_Flag is 0, FCS_Field_Size depends on Single_Segment_Flag: if Single_Segment_Flag is set, \
                    FCS_Field_Size is {n}. Otherwise, FCS_Field_Size is {n}; Frame_Content_Size is not provided.";
    let [with, without] = rfc.numbers::<2>("§3.1.1.1.1.1", sentence)?;
    let more: Vec<u64> = row[2..].iter().map(|cell| number(cell)).collect::<Result<_>>()?;
    let sizes = [with, without].map(|first| [&[first][..], &more[..]].concat());
    let about = "FCS_Field_Size by Frame_Content_Size_Flag, when Single_Segment_Flag is set (§3.1.1.1.1.1).";
    out.define("FCS_Field_Size_of_segment", about, "Array Nat", format!("#{}", list(&sizes[0], 4)));
    let about =
        "FCS_Field_Size by Frame_Content_Size_Flag, when Single_Segment_Flag is not set (§3.1.1.1.1.1).";
    out.define("FCS_Field_Size", about, "Array Nat", format!("#{}", list(&sizes[1], 4)));
    let about = rfc.quote("§3.1.1.1.1.6", &["It also specifies the size of this field"])?;
    let title = "Table 5: Dictionary_ID_Flag";
    let ids = named(rfc, "§3.1.1.1.1.6", &["Dictionary_ID_Flag", "0", "1", "2", "3"], title)?;
    let [row] = &ids.rows[..] else { bail!("several rows for a flag") };
    ensure!(row[0] == "DID_Field_Size", "{row:?}");
    let sizes: Vec<u64> = row[1..].iter().map(|cell| number(cell)).collect::<Result<_>>()?;
    let about = format!("DID_Field_Size by Dictionary_ID_Flag. {about}.");
    out.define("DID_Field_Size", &about, "Array Nat", format!("#{}", list(&sizes, 4)));
    let ids = "One byte can represent an ID 0-{n}; {n} bytes can represent an ID 0-{n}; {n} bytes can represent an ID 0-{n}.";
    let [one, two, of_two, four, of_four] = rfc.numbers::<5>("§3.1.1.1.3", ids)?;
    ensure!(
        sizes == [0, 1, two, four]
            && [(1, one), (two, of_two), (four, of_four)]
                .iter()
                .all(|(bytes, last)| *last == (1 << (8 * bytes)) - 1),
        "the fields of a Dictionary_ID have other sizes"
    );

    let window = named(rfc, "§3.1.1.1.2", &["Bit Number", "7-3", "2-0"], "Table 6: Window_Descriptor")?;
    ensure!(window.rows == [["Field Name", "Exponent", "Mantissa"]], "{:?}", window.rows);
    out.define(
        "Exponent",
        "Exponent, in Window_Descriptor (§3.1.1.1.2).",
        "Field",
        bits_of(&window.head[1])?,
    );
    out.define(
        "Mantissa",
        "Mantissa, in Window_Descriptor (§3.1.1.1.2).",
        "Field",
        bits_of(&window.head[2])?,
    );
    let formulas = equations(&rfc.paragraph("§3.1.1.1.2", "windowLog =")?.text(), &[])?;
    out.put("\n/-- Window_Size, by \"the following formulas\" (§3.1.1.1.2). -/\n");
    out.put(&function_of("Window_Size", "Window_Size", &["Exponent", "Mantissa"], &formulas)?);
    let least_and_most = "The minimum Window_Size is {n} KB. The maximum Window_Size is (1<<{n}) + {n}*(1<<{n}) bytes, which is {w} TB.";
    let values = rfc.says("§3.1.1.1.2", least_and_most)?;
    let own: Vec<u64> = values[..4].iter().map(|value| number(value)).collect::<Result<_>>()?;
    let [kib, a, b, c] = own[..] else { unreachable!("four numbers") };
    ensure!(
        hundredths(&values[4])? << 40 == 100 * ((1 << a) + b * (1 << c)),
        "the largest window is not {} TB",
        values[4]
    );
    // What the text says of the least and the largest one is what the formulas give.
    let size =
        |exponent: u64, mantissa: u64| (1u64 << (10 + exponent)) + (1 << (10 + exponent)) / 8 * mantissa;
    ensure!(
        size(0, 0) == 1024 * kib && size(31, 7) == (1 << a) + b * (1 << c),
        "the formulas give other windows"
    );

    let (below, from) = reserved_ids(rfc, "§3.1.1.1.3", "(1 << {n})")?;
    let about = "Identifiers of dictionaries that are \"reserved for use only with dictionaries that have been registered with IANA\": the \
                 ones below this, \"low range: <= 32767\" (§3.1.1.1.3, §5).";
    out.define("reservedBelow", about, "Nat", below);
    let about = "And those from this one on, \"high range: >= (1 << 31)\" (§3.1.1.1.3, §5).";
    out.define("reservedFrom", about, "Nat", from);
    let sizes = "FCS_Field_Size can be equal to {n} (not present), {n}, {n}, {n}, or {n} bytes.";
    let sizes = rfc.numbers::<5>("§3.1.1.1.4", sizes)?;
    let content = named(rfc, "§3.1.1.1.4", &["FCS Field Size", "Range"], "Table 7: Frame_Content_Size")?;
    let expected = [
        ("0", "unknown"),
        ("1", "0 - 255"),
        ("2", "256 - 65791"),
        ("4", "0 - 2^(32) - 1"),
        ("8", "0 - 2^(64) - 1"),
    ];
    ensure!(
        content.rows.iter().zip(expected).all(|(row, own)| (row[0].as_str(), row[1].as_str()) == own),
        "{:?}",
        content.rows
    );
    ensure!(content.rows.len() == expected.len(), "{} ranges", content.rows.len());
    // The sizes are those of the table, and all but the one with an offset are read as they are.
    let read = "When FCS_Field_Size is {n}, {n}, or {n} bytes, the value is read directly.";
    let read = rfc.numbers::<3>("§3.1.1.1.4", read)?;
    let [size, offset] =
        rfc.numbers::<2>("§3.1.1.1.4", "When FCS_Field_Size is {n}, the offset of {n} is added.")?;
    ensure!(
        content.rows.iter().map(|row| row[0].clone()).eq(sizes.iter().map(u64::to_string))
            && sizes == [0, read[0], size, read[1], read[2]],
        "FCS_Field_Size is one of {sizes:?}, and {read:?} are read directly"
    );
    ensure!(size == 2 && offset + 0xFFFF == 65791, "the offset {offset} is not that of the table");
    out.define(
        "contentSizeOffset",
        "\"When FCS_Field_Size is 2, the offset of 256 is added\" (§3.1.1.1.4).",
        "Nat",
        offset,
    );

    let head = ["Magic_Number", "Frame_Size", "User_Data"];
    let skippable = named(rfc, "§3.1.2", &head, "Table 19: Skippable Frames")?;
    ensure!(skippable.rows.len() == 1 && skippable.rows[0][2] == "n bytes", "{:?}", skippable.rows);
    let (magic, size) = (bytes_of(&skippable.rows[0][0])?.0, bytes_of(&skippable.rows[0][1])?.0);
    ensure!(magic == own_magic_bytes(rfc)?, "the magic number of a skippable frame has {magic} bytes");
    let values = rfc.numbers::<2>("§3.1.2", "Value: 0x184D2A5?, which means any value from {n} to {n}.")?;
    ensure!(
        values[1] == values[0] + 15 && values[0] % 16 == 0,
        "not 16 values that differ in their last digit"
    );
    out.define("frameSizeBytes", "How many bytes Frame_Size has (§3.1.2).", "Nat", size);
    let own = "This field is represented using {n} bytes, little-endian format, unsigned {n} bits.";
    let [bytes, bits] = rfc.numbers::<2>("§3.1.2", own)?;
    let [most] =
        rfc.numbers::<1>("§3.1.2", "This means User_Data can't be bigger than (2^({n}) -1) bytes.")?;
    ensure!(
        bytes == size && bits == 8 * bytes && most == bits,
        "Frame_Size has {bytes} bytes, {bits} bits and {most} bits"
    );
    let about = "The first magic number of skippable frames, of 16 that follow one another (§3.1.2).";
    out.define("skippableMagic", about, "Nat", format!("0x{:X}", values[0]));
    Ok((number_of_frames, (below, from)))
}

/// "Magic_Number: 4 bytes, little-endian format. Value: 0x184D2A5?" (§3.1.2).
fn own_magic_bytes(rfc: &mut Reading) -> Result<u64> {
    let [bytes] = rfc.numbers::<1>("§3.1.2", "Magic_Number: {n} bytes, little-endian format.")?;
    Ok(bytes)
}

/// The two ranges of identifiers that are reserved: those below the first number, and those from the second one on.
fn reserved_ids(rfc: &mut Reading, section: &str, power: &str) -> Result<(u64, u64)> {
    let [low] = rfc.numbers::<1>(section, "low range: <= {n}")?;
    let [shift] = rfc.numbers::<1>(section, &format!("high range: >= {power}"))?;
    Ok((low + 1, 1 << shift))
}

/// Values and their names in a table, as constructors that have the same names with a small letter.
fn enumeration(table: &Boxed, is_reversed: bool) -> Result<Vec<(String, String)>> {
    let mut found = Vec::new();
    for (i, row) in table.rows.iter().enumerate() {
        let (value, name) = if is_reversed { (&row[1], &row[0]) } else { (&row[0], &row[1]) };
        ensure!(number(value)? == i as u64, "`{name}` has the value {value}, and not {i}");
        // `RLE_Block` is `rle_Block`, and `Raw_Block` is `raw_Block`.
        let (first, rest) = name.split_at(name.find('_').unwrap_or(name.len()));
        found.push((first.to_lowercase() + rest, format!("{value}: {name}")));
    }
    Ok(found)
}

/// §3.1.1.2.
fn blocks(rfc: &mut Reading, out: &mut Module) -> Result<()> {
    let block =
        named(rfc, "§3.1.1.2", &["Block_Header", "Block_Content"], "Table 8: The Structure of a Block")?;
    ensure!(block.rows.len() == 1 && block.rows[0][1] == "n bytes", "{:?}", block.rows);
    let (header, _) = bytes_of(&block.rows[0][0])?;
    let [again] =
        rfc.numbers::<1>("§3.1.1.2", "Block_Header uses {n} bytes, written using little-endian convention.")?;
    ensure!(again == header, "Block_Header has {header} and {again} bytes");
    out.define("blockHeaderBytes", "How many bytes Block_Header has (§3.1.1.2).", "Nat", header);
    let fields =
        named(rfc, "§3.1.1.2", &["Last_Block", "Block_Type", "Block_Size"], "Table 9: Block_Header")?;
    let [row] = &fields.rows[..] else { bail!("several rows of bits") };
    for (name, bits) in fields.head.iter().zip(row) {
        out.define(name, &format!("{name}, in Block_Header (§3.1.1.2)."), "Field", bits_of(bits)?);
    }
    ensure!(
        range(row[2].trim_start_matches("bits "))?.1 == 8 * header - 1,
        "Block_Size does not end with the header"
    );
    let types = named(rfc, "§3.1.1.2.2", &["Value", "Block_Type"], "Table 10: The Four Block Types")?;
    let types = enumeration(&types, false)?;
    ensure!(types.len() == 4, "{} types of blocks", types.len());
    out.enumerate("BlockType", "What Block_Type says (§3.1.1.2.2).", &types);
    let sentence = "The size of Block_Content is limited by Block_Maximum_Size, which is the smallest of: * Window_Size * {n} KB";
    let [kib] = rfc.numbers::<1>("§3.1.1.2.4", sentence)?;
    let about = "Block_Maximum_Size is \"the smallest of\" Window_Size and this, 128 KB (§3.1.1.2.4).";
    out.define("mostBlock", about, "Nat", kib * 1024);
    Ok(())
}

/// What a Size_Format says.
struct Format {
    /// How many streams there are.
    streams: u64,
    /// How many bytes the header has.
    header: u64,
    /// The smallest Regenerated_Size.
    least: u64,
    /// Where Regenerated_Size and Compressed_Size are in it.
    regenerated: (u64, u64),
    compressed: Option<(u64, u64)>,
}

/// §3.1.1.3.1.
fn literals(rfc: &mut Reading, out: &mut Module) -> Result<()> {
    let parts = named(rfc, "§3.1.1.3.1", &["Literals_Section_Header"], "Table 11: Compressed Literals")?;
    let own =
        ["[Huffman_Tree_Description]", "[Jump_Table]", "Stream_1", "[Stream_2]", "[Stream_3]", "[Stream_4]"];
    ensure!(parts.rows.iter().map(|row| row[0].as_str()).eq(own), "the parts are {:?}", parts.rows);
    let section = "§3.1.1.3.1.1";
    let headers = "It's a byte-aligned variable-size bit field, ranging from {n} to {n} bytes, using little-endian convention.";
    let headers = rfc.numbers::<2>(section, headers)?;
    let sizes = named(rfc, section, &["Literals_Block_Type", "2 bits"], "Table 12: Literals_Section_Header")?;
    let names = ["Literals_Block_Type", "Size_Format", "Regenerated_Size", "[Compressed_Size]"];
    let sizes: Vec<_> = rows(&sizes, &names)?
        .into_iter()
        .map(|size| range(size.trim_end_matches("bits")))
        .collect::<Result<_>>()?;
    // Where they are: the table has the lowest bits first.
    rfc.says(section, "In this representation, bits at the top are the lowest bits.")?;
    let first = "The Literals_Block_Type field uses the two lowest bits of the first byte, describing four different block types:";
    rfc.says(section, first)?;
    let types = named(rfc, section, &["Literals_Block_Type", "Value"], "Table 13: Literals_Block_Type")?;
    let types = enumeration(&types, true)?;
    ensure!(
        types.len() == 4 && sizes[0] == (2, 2) && sizes[1] == (1, 2),
        "the first two fields have other sizes"
    );
    let second = rfc.numbers::<2>(section, "Its value is (Literals_Section_Header[0]>>{n}) & {n}.")?;
    ensure!(second == [2, 3], "Size_Format is somewhere else: {second:?}");
    out.define(
        "Literals_Block_Type",
        "Literals_Block_Type, in Literals_Section_Header (§3.1.1.3.1.1).",
        "Field",
        field(0, 1),
    );
    out.define(
        "Size_Format",
        "Size_Format, in Literals_Section_Header, where it has two bits (§3.1.1.3.1.1).",
        "Field",
        field(2, 3),
    );
    out.enumerate("LiteralsBlockType", "What Literals_Block_Type says (§3.1.1.3.1.1).", &types);

    // Raw_Literals_Block and RLE_Literals_Block. The formulas say where the size is: after so many bits of the first byte.
    let short = "Size_Format == 00 or 10: Size_Format uses {n} bit. Regenerated_Size uses {n} bits (value 0-{n}). \
                 Literals_Section_Header uses {n} byte. Regenerated_Size = Literal_Section_Header[0]>>{n}.";
    let [format, size, most, header, shift] = rfc.numbers::<5>(section, short)?;
    ensure!(
        2 + format == shift && shift + size == 8 * header && most == (1 << size) - 1,
        "the short format is another one"
    );
    let one =
        Format { streams: 1, header, least: 0, regenerated: (shift, shift + size - 1), compressed: None };
    let long = "Size_Format == 01: Size_Format uses {n} bits. Regenerated_Size uses {n} bits (values 0-{n}). \
                Literals_Section_Header uses {n} bytes. Regenerated_Size = (Literals_Section_Header[0]>>{n}) + \
                (Literals_Section_Header[1]<<{n}).";
    let [format, size, most, header, shift, second] = rfc.numbers::<6>(section, long)?;
    ensure!(
        2 + format == shift && second == 8 - shift && shift + size == 8 * header && most == (1 << size) - 1,
        "01"
    );
    let two =
        Format { streams: 1, header, least: 0, regenerated: (shift, shift + size - 1), compressed: None };
    let longer = "Size_Format == 11: Size_Format uses {n} bits. Regenerated_Size uses {n} bits (values 0-{n}). \
                  Literals_Section_Header uses {n} bytes. Regenerated_Size = (Literals_Section_Header[0]>>{n}) + \
                  (Literals_Section_Header[1]<<{n}) + (Literals_Section_Header[2]<<{n}).";
    let [format, size, most, header, shift, second, third] = rfc.numbers::<7>(section, longer)?;
    let follows = second == 8 - shift && third == 16 - shift && shift + size == 8 * header;
    ensure!(2 + format == shift && follows && most == (1 << size) - 1, "11");
    let three =
        Format { streams: 1, header, least: 0, regenerated: (shift, shift + size - 1), compressed: None };
    let short = || Format { regenerated: one.regenerated, compressed: None, ..one };
    let plain = [short(), two, short(), three];
    let about = "How the header of a Raw_Literals_Block or RLE_Literals_Block is, by two bits: Size_Format is only the first of them when \
                 that is 0 (§3.1.1.3.1.1).";
    put_formats(out, "plainFormats", about, &plain);

    // Compressed_Literals_Block and Treeless_Literals_Block, whose Size_Format "always uses 2 bits".
    let mut formats = Vec::new();
    for (value, streams) in
        [("00", "A single stream."), ("01", "{n} streams."), ("10", "{n} streams."), ("11", "{n} streams.")]
    {
        let sentence = format!(
            "Size_Format == {value}: {streams} Both Regenerated_Size and Compressed_Size use {{n}} bits (values {{n}}-{{n}}). \
             Literals_Section_Header uses {{n}} bytes."
        );
        let values: Vec<u64> =
            rfc.says(section, &sentence)?.iter().map(|value| number(value)).collect::<Result<_>>()?;
        let (streams, values) = if value == "00" { (1, &values[..]) } else { (values[0], &values[1..]) };
        let [size, least, most, header] = values[..] else { bail!("{values:?}") };
        ensure!(
            most == (1 << size) - 1 && 4 + 2 * size == 8 * header,
            "the sizes of {value} do not fill the header"
        );
        // Each stream but the last one has a quarter of them, rounded up, and that one has the rest.
        ensure!(
            (streams - 1) * least.div_ceil(streams) == least,
            "{least} literals are not for {streams} streams"
        );
        formats.push(Format {
            streams,
            header,
            least,
            regenerated: (4, 3 + size),
            compressed: Some((4 + size, 3 + 2 * size)),
        });
    }
    ensure!(formats.iter().map(|one| one.streams).eq([1, 4, 4, 4]), "the numbers of streams are others");
    let all = plain.iter().chain(&formats);
    let own = all.clone().map(|one| one.header);
    ensure!(
        (own.clone().min(), own.max()) == (Some(headers[0]), Some(headers[1])),
        "the headers have not {headers:?} bytes"
    );
    let regenerated = all.clone().map(|one| one.regenerated.1 + 1 - one.regenerated.0);
    let compressed = all.map(|one| one.compressed.map_or(0, |(low, high)| high + 1 - low));
    let ends = |sizes: &[u64]| (sizes.iter().copied().min(), sizes.iter().copied().max());
    let own = [regenerated.collect::<Vec<_>>(), compressed.collect()].map(|sizes| ends(&sizes));
    ensure!(
        own == [sizes[2], sizes[3]].map(|(least, most)| (Some(least), Some(most))),
        "the smallest and largest fields are not those of table 12"
    );
    let about = "How the header of a Compressed_Literals_Block or Treeless_Literals_Block is, by Size_Format, which \"always uses 2 bits\" \
                 (§3.1.1.3.1.1).";
    put_formats(out, "compressedFormats", about, &formats);

    rfc.says("§3.1.1.3.1.5", "Total_Streams_Size = Compressed_Size - Huffman_Tree_Description_Size")?;
    let [table, each, streams] = rfc.numbers::<3>(
        "§3.1.1.3.1.6",
        "The Jump_Table is {n} bytes long and consists of three {n}-byte little-endian fields, describing the compressed sizes of the \
         first {n} streams.",
    )?;
    ensure!(table == each * streams, "{table} bytes are not {streams} times {each}");
    let sentence = "Stream4_Size = Total_Streams_Size - {n} - Stream1_Size - Stream2_Size - Stream3_Size";
    let [less] = rfc.numbers::<1>("§3.1.1.3.1.6", sentence)?;
    ensure!(table == 6 && less == table, "the jump table has {table} bytes, and {less} are taken away");
    let about = "\"The Jump_Table is 6 bytes long and consists of three 2-byte little-endian fields\" (§3.1.1.3.1.6).";
    out.define("jumpTableBytes", about, "Nat", table);
    Ok(())
}

fn put_formats(out: &mut Module, name: &str, about: &str, formats: &[Format]) {
    let shown: Vec<String> = formats
        .iter()
        .map(|one| {
            let compressed = one.compressed.map_or("⟨0, 0⟩".to_string(), |(low, high)| field(low, high));
            let regenerated = field(one.regenerated.0, one.regenerated.1);
            format!("⟨{}, {}, {}, {regenerated}, {compressed}⟩", one.streams, one.header, one.least)
        })
        .collect();
    out.define(name, about, "Array SizeFormat", format!("#{}", list(&shown, 2)));
}

/// §3.1.1.3.2.
fn sequences(rfc: &mut Reading, out: &mut Module) -> Result<()> {
    let section = "§3.1.1.3.2.1";
    rfc.leave(section, "* Number_of_Sequences", "the name of an item")?;
    rfc.leave(section, "* Symbol_Compression_Modes", "the name of an item")?;
    let first = "* if (byte0 < {n}): Number_of_Sequences = byte0. Uses {n} byte.";
    let [short, one] = rfc.numbers::<2>(section, first)?;
    let second = "* if (byte0 < {n}): Number_of_Sequences = ((byte0 - {n}) << {n}) + byte1. Uses {n} bytes.";
    let [long, less, shift, two] = rfc.numbers::<4>(section, second)?;
    let third = "* if (byte0 == {n}): Number_of_Sequences = byte1 + (byte2 << {n}) + {n}. Uses {n} bytes.";
    let [last, shift2, more, three] = rfc.numbers::<4>(section, third)?;
    ensure!(
        less == short && last == long && (shift, shift2) == (8, 8) && (one, two, three) == (1, 2, 3),
        "the forms are others"
    );
    out.define(
        "shortCount",
        "The first byte0 for which Number_of_Sequences has two bytes (§3.1.1.3.2.1).",
        "Nat",
        short,
    );
    out.define("longCount", "The byte0 for which it has three (§3.1.1.3.2.1).", "Nat", long);
    out.define(
        "longCountOffset",
        "What is added to a number of three bytes (§3.1.1.3.2.1).",
        "Nat",
        format!("0x{more:X}"),
    );
    let modes = named(rfc, section, &["Bit Number", "Field Name"], "Table 14: Symbol_Compression_Modes")?;
    let own = ["Literal_Lengths_Mode", "Offsets_Mode", "Match_Lengths_Mode", "Reserved"];
    ensure!(modes.rows.len() == own.len(), "{} modes", modes.rows.len());
    for (row, name) in modes.rows.iter().zip(own) {
        ensure!(row[1] == name, "`{}` is where `{name}` should be", row[1]);
        out.define(
            name,
            &format!("{name}, in Symbol_Compression_Modes (§3.1.1.3.2.1)."),
            "Field",
            bits_of(&row[0])?,
        );
    }
    let title = "Table 15: Literals_Lengths_Mode, Offsets_Mode, and Match_Lengths_Mode";
    let modes = enumeration(&named(rfc, section, &["Value", "Compression_Mode"], title)?, false)?;
    ensure!(modes.len() == 4, "{} values of a mode", modes.len());
    out.enumerate("CompressionMode", "What each of these says (§3.1.1.3.2.1).", &modes);
    let logs = "the maximum allowed accuracy log for literals length code and match length code tables is {n}, and the maximum accuracy \
                log for the offset code table is {n}.";
    let [lengths, offsets] = rfc.numbers::<2>(section, logs)?;
    let about = "\"the maximum allowed accuracy log for literals length code and match length code tables\" (§3.1.1.3.2.1).";
    out.define("mostLengthLog", about, "Nat", lengths);
    out.define(
        "mostOffsetLog",
        "\"the maximum accuracy log for the offset code table\" (§3.1.1.3.2.1).",
        "Nat",
        offsets,
    );

    let section = "§3.1.1.3.2.1.1";
    for (title, name, what, below) in [
        ("Literals_Length_Code", "literalsLengthCodes", "literals", "Table 16: Literals Length Codes"),
        ("Match_Length_Code", "matchLengthCodes", "match", "Table 17: Match Length Codes"),
    ] {
        let (sentence, more) = if what == "literals" {
            (
                "Literals length codes are values ranging from {n} to {n}, inclusive. They define lengths from {n} to {n} bytes.",
                0,
            )
        } else {
            (
                "Match length codes are values ranging from {n} to {n}, inclusive. They define lengths from {n} to {n} bytes.",
                3,
            )
        };
        let [first, last, least, most] = rfc.numbers::<4>(section, sentence)?;
        let table = named(rfc, section, &[title, "Baseline", "Number_of_Bits"], below)?;
        let codes = codes(&table, more).with_context(|| title)?;
        ensure!(
            first == 0 && codes.len() as u64 == last + 1 && codes[0][0] == least,
            "{title} has other codes"
        );
        let end = codes[codes.len() - 1];
        ensure!(end[0] + (1 << end[1]) == most + 1, "the lengths of {title} do not end at {most}");
        let about = format!("{title}: the Baseline and the Number_of_Bits of each code (§3.1.1.3.2.1.1).");
        out.define(name, &about, "Array (Nat × Nat)", format!("#{}", list(&tuples(&codes), 12)));
    }
    let [largest] = rfc.numbers::<1>(
        section,
        "At the time of this writing, the reference decoder supports a maximum N value of {n}.",
    )?;
    out.define(
        "mostOffsetCode",
        "\"the reference decoder supports a maximum N value of 31\" (§3.1.1.3.2.1.1).",
        "Nat",
        largest,
    );
    // `readNBits(offsetCode)` is what is read, and an argument here.
    let formula = rfc.paragraph(section, "Offset_Value = (1 << offsetCode)")?.text();
    let (value, offset) = formula.split_once(';').context("one formula")?;
    let value = equations(&value.replace("readNBits(offsetCode)", "extra"), &[])?;
    out.put("\n/-- \"Offset_Value = (1 << offsetCode) + readNBits(offsetCode)\", where `extra` is what is read (§3.1.1.3.2.1.1). -/\n");
    out.put(&function_of("Offset_Value", "Offset_Value", &["offsetCode", "extra"], &value)?);
    let offset = offset.split_whitespace().collect::<Vec<_>>().join(" ");
    let said = "if (Offset_Value > 3) Offset = Offset_Value - 3;";
    ensure!(offset == said, "`{offset}` is not `{said}`");
    let [special] =
        rfc.numbers::<1>("§3.1.1.4", "if Offset_Value > {n}, then the offset is Offset_Value - 3")?;
    ensure!(special == 3, "{special} values are special");
    out.define(
        "repeatCodes",
        "How many values \"define \"repeat codes\"\" (§3.1.1.3.2.1.1, §3.1.1.4).",
        "Nat",
        special,
    );
    Ok(())
}

/// The Baseline and the Number_of_Bits of each code. In the first row are several codes without additional bits, whose lengths are the
/// code and `more`, and after it each code begins where the lengths of the one before it end.
fn codes(table: &Boxed, more: u64) -> Result<Vec<[u64; 2]>> {
    let mut found: Vec<[u64; 2]> = Vec::new();
    let mut next = more;
    for row in &table.rows {
        let [code, base, bits] = &row[..] else { bail!("a row of {} cells", row.len()) };
        let bits = number(bits)?;
        if let Some((first, last)) = code.split_once('-') {
            let own = ["length".to_string(), format!("{} + {more}", table.head[0])];
            ensure!(
                first == "0" && found.is_empty() && bits == 0 && own.contains(base),
                "the codes {code} are not the first ones"
            );
            found.extend((0..=number(last)?).map(|code| [code + more, 0]));
            next = found.len() as u64 + more;
            continue;
        }
        let base = number(base)?;
        ensure!(number(code)? == found.len() as u64, "the code {code} is not in its place");
        ensure!(base == next, "the lengths of the code {code} begin at {base}, and not at {next}");
        found.push([base, bits]);
        next = base + (1 << bits);
    }
    Ok(found)
}

/// §3.1.1.5, with table 18.
fn offsets(rfc: &mut Reading, out: &mut Module, examples: &mut Module) -> Result<()> {
    let sentence = "Repeated_Offset1 ({n}), Repeated_Offset2 ({n}), and Repeated_Offset3 ({n}), unless a dictionary is used";
    let first = rfc.numbers::<3>("§3.1.1.5", sentence)?;
    out.define("firstOffsets", "The \"starting offset history\" (§3.1.1.5).", "List Nat", list(&first, 3));
    let head = [
        "offset_value",
        "literals_length",
        "Repeated_Offset1",
        "Repeated_Offset2",
        "Repeated_Offset3",
        "Comment",
    ];
    let table = named(rfc, "§3.1.1.5", &head, "Table 18: Repeated_Offsets")?;
    // What each row shows, the first one the starting values.
    let comments = [
        "starting values",
        "non-repeat",
        "repeat 1; no change",
        "non-repeat",
        "non-repeat",
        "non-repeat",
        "repeat 2; swap 1 & 2",
        "repeat 3; rotate 3 to 1",
        "insert resolved offset",
        "repeat 2",
    ];
    ensure!(
        table.rows.iter().map(|row| row[5].as_str()).eq(comments),
        "the rows show something else: {:?}",
        table.rows
    );
    let (start, rows) = table.rows.split_first().context("no rows")?;
    ensure!(start[..2] == ["", ""], "the starting values have an offset or a length");
    let cells = |row: &[String]| row.iter().map(|cell| number(cell)).collect::<Result<Vec<_>>>();
    ensure!(cells(&start[2..5])? == first, "the first row has not the starting values");
    let mut found: Vec<[u64; 5]> = Vec::new();
    for row in rows {
        found.push(cells(&row[..5])?.try_into().ok().context("five numbers")?);
    }
    let about = "Table 18 (§3.1.1.5), with its corrections: the offset value and the literals length of each sequence, and the three offsets \
                 after it.";
    let of = "List (Nat × Nat × Nat × Nat × Nat)";
    examples.define("repeatedOffsets", about, of, list(&tuples(&found), 4));
    Ok(())
}

/// §3.1.1.3.2.2, §4.1.1 and appendix A.
fn distributions(rfc: &mut Reading, out: &mut Module, examples: &mut Module) -> Result<()> {
    for (section, title, name) in [
        ("§3.1.1.3.2.2.1", "literalsLength_defaultDistribution", "literalsLengthDefault"),
        ("§3.1.1.3.2.2.2", "matchLengths_defaultDistribution", "matchLengthDefault"),
        ("§3.1.1.3.2.2.3", "offsetCodes_defaultDistribution", "offsetDefault"),
    ] {
        let sentence = "The decoding table uses an accuracy log of {n} bits ({n} states)";
        // For offsets it goes on: the largest code, and the largest offset, with all of the additional bits of that code.
        let more = " and supports a maximum N value of {n}, allowing offset values up to {n}.";
        let is_offset = name == "offsetDefault";
        let own = format!("{sentence}{}", if is_offset { more } else { "." });
        let own = rfc.says(section, &own)?.iter().map(|value| number(value)).collect::<Result<Vec<_>>>()?;
        let (log, states) = (own[0], own[1]);
        ensure!(states == 1 << log, "{states} states");
        let text = rfc.paragraph(section, &format!("short {title}["))?.text();
        let points = distribution(&text, title, log).with_context(|| title)?;
        if let [last, most] = own[2..] {
            // The three special values are none of the offsets.
            ensure!(
                points.len() as u64 == last + 1 && most == (2 << last) - 1 - 3,
                "the largest offset is not {most}"
            );
        }
        out.define(&format!("{name}Log"), &format!("The accuracy log of {title} ({section})."), "Nat", log);
        out.define(name, &format!("{title} ({section})."), "List Int", list(&points, 24));
    }
    let [more] =
        rfc.numbers::<1>("§4.1.1", "lowest 4 bits of the first byte, then Accuracy_Log = low4bits + {n}.")?;
    out.define("leastLog", "\"Accuracy_Log = low4bits + 5\" (§4.1.1).", "Nat", more);
    out.define("low4bits", "\"the lowest 4 bits of the first byte\" (§4.1.1).", "Field", field(0, 3));
    let values =
        named(rfc, "§4.1.1", &["Value Read", "Value Decoded", "Bits Used"], "Table 20: Values Decoded")?;
    let mut found = Vec::new();
    for row in &values.rows {
        let ((a, b), (c, d)) = (range(&row[0])?, range(&row[1])?);
        ensure!(b - a == d - c, "{row:?} are not as many");
        found.push([a, b, c, number(&row[2])?]);
    }
    let about = "Table 20 (§4.1.1): the first and the last value that is read, the first one that is decoded, and the bits used, for \
                 values from 0 to 157.";
    examples.define("smallValues", about, "List (Nat × Nat × Nat × Nat)", list(&tuples(&found), 4));
    let [symbols] = rfc.numbers::<1>("§4.1.1", "That expected number of symbols never exceeds {n}.")?;
    out.define("mostSymbols", "How many symbols a table is for at most (§4.1.1).", "Nat", symbols);
    let step = rfc.paragraph("§4.1.1", "position +=")?.text();
    let (first, second) = step.split_once(';').context("one formula")?;
    let more = first.trim().strip_prefix("position +=").context("no step")?;
    let mask = second.trim().trim_end_matches(';').strip_prefix("position &=").context("no mask")?;
    let step = equations(&format!("next = (position + {more}) & ({mask})"), &[])?;
    let about = "The rule for \"each successor position\": \"position += (tableSize >> 1) + (tableSize >> 3) + 3; position &= tableSize - \
                 1;\" (§4.1.1).";
    out.put(&format!("\n/-- {about} -/\n"));
    out.put(&function_of("nextPosition", "next", &["tableSize", "position"], &step)?);

    let head = ["state order", "0", "1", "2", "3", "4"];
    let states = named(rfc, "§4.1.1", &head, "Table 21: Baseline Assignments")?;
    let names = ["width", "Number_of_Bits", "range number", "Baseline", "range"];
    ensure!(
        states.rows.iter().map(|row| row[0].as_str()).eq(names),
        "the rows of table 21 are {:?}",
        states.rows
    );
    let cells = |row: usize| states.rows[row][1..].iter().map(|cell| range(cell)).collect::<Result<Vec<_>>>();
    let one = |row: usize| {
        Ok::<_, anyhow::Error>(cells(row)?.into_iter().map(|(first, _)| first).collect::<Vec<_>>())
    };
    let (width, bits_, numbers, base, ranges) = (one(0)?, one(1)?, one(2)?, one(3)?, cells(4)?);
    // "the space of probabilities is divided into 8 equal parts": the shares have 16 states each, and are counted from 0.
    ensure!(
        (0..5).all(|i| {
            width[i] == 1 << bits_[i]
                && base[i] == 16 * numbers[i]
                && ranges[i] == (base[i], base[i] + width[i] - 1)
        }),
        "the ranges of table 21 are not those of its numbers of bits"
    );
    let pairs: Vec<[u64; 2]> = bits_.iter().zip(&base).map(|(bits, base)| [*bits, *base]).collect();
    let about = "Table 21 (§4.1.1): the Number_of_Bits and the Baseline of the five states of a symbol, when the Accuracy_Log is 7.";
    examples.define("fiveStates", about, "List (Nat × Nat)", list(&tuples(&pairs), 5));

    for (section, title, name, states, below) in [
        ("§A.1", "Literals Length Code Table", "literalsLengthTable", 64, "Table 28: Literals Length Code"),
        ("§A.2", "Match Length Code Table", "matchLengthTable", 64, "Table 29: Match Length Code Table"),
        ("§A.3", "Offset Code Table", "offsetTable", 32, "Table 30: Offset Code"),
    ] {
        let table = named(rfc, section, &["State", "Symbol", "Number_Of_Bits", "Base"], below)?;
        let cells = decoding_table(&table, states).with_context(|| title)?;
        let about = format!(
            "{title}: the Symbol, the Number_Of_Bits and the Base of each state (appendix {section}, with its correction)."
        );
        examples.define(name, &about, "List (Nat × Nat × Nat)", list(&tuples(&cells), 12));
    }
    Ok(())
}

/// The numbers of `short <title>[36] = { 4, 3, … };`. "For the purpose of calculating total allocated probability points", a
/// probability of -1 "counts as 1", and the total is that of the accuracy log.
fn distribution(text: &str, title: &str, log: u64) -> Result<Vec<i64>> {
    let rest = text.trim_start().strip_prefix(&format!("short {title}[")).context("no such list")?;
    let (size, rest) = rest.split_once("] =").context("no size")?;
    let inside = rest.trim().strip_prefix('{').and_then(|rest| rest.strip_suffix("};")).context("no list")?;
    let items = inside.split(',').map(str::trim).filter(|item| !item.is_empty());
    let points: Vec<i64> = items.map(str::parse).collect::<Result<_, _>>()?;
    ensure!(points.len() as u64 == number(size)?, "{} numbers, and not {size}", points.len());
    let total: i64 = points.iter().map(|point| point.abs()).sum();
    ensure!(total == 1 << log, "a total of {total}, and not of {}", 1 << log);
    Ok(points)
}

/// The rows of a table of appendix A: the symbol, the number of bits and the base of each state.
fn decoding_table(table: &Boxed, states: u64) -> Result<Vec<[u64; 3]>> {
    let rows = table.rows.iter().map(|row| row.iter().map(|cell| number(cell)).collect::<Result<Vec<_>>>());
    let mut found = Vec::new();
    for row in rows {
        let [state, symbol, bits, base] = row?[..] else { bail!("a row without four cells") };
        ensure!(state == found.len() as u64, "the state {state} is not in its place");
        found.push([symbol, bits, base]);
    }
    ensure!(found.len() as u64 == states, "{} states, and not {states}", found.len());
    Ok(found)
}

/// `if Weight == 0 Number_of_Bits = 0 else Number_of_Bits = …`, or with the cases the other way round, as a function in which 0
/// stands for 0.
fn conversion(text: &str, to: &str, from: &str) -> Result<Vec<(String, Expr)>> {
    let line = text.split_whitespace().collect::<Vec<_>>().join(" ");
    let zero = format!("{to} = 0");
    let first = line.strip_prefix(&format!("if {from} == 0 {zero} else "));
    let second = line
        .strip_prefix(&format!("if {from} > 0 "))
        .and_then(|rest| rest.strip_suffix(&format!(" else {zero}")));
    let formula = first.or(second).with_context(|| format!("`{line}` has not two cases"))?;
    let value =
        formula.strip_prefix(&format!("{to} = ")).with_context(|| format!("`{formula}` gives no {to}"))?;
    equations(&format!("{to} = {from} == 0 ? 0 : {value}"), &[])
}

/// §4.2.
fn trees(rfc: &mut Reading, out: &mut Module, examples: &mut Module) -> Result<()> {
    let [most] =
        rfc.numbers::<1>("§4.2.1", "This specification limits the maximum code length to {n} bits.")?;
    out.define(
        "mostTreeDepth",
        "\"This specification limits the maximum code length to 11 bits\" (§4.2.1).",
        "Nat",
        most,
    );
    let numbers_of = |table: &Boxed| -> Result<Vec<u64>> {
        let is_in_order = table.rows.iter().enumerate().all(|(i, row)| row[0] == i.to_string());
        ensure!(is_in_order, "the literal values are not 0, 1, 2 and so on");
        table.rows.iter().map(|row| number(&row[1])).collect()
    };
    let to_bits = conversion(&rfc.code("§4.2.1", "if Weight == 0")?, "Number_of_Bits", "Weight")?;
    let title = "Table 22: Huffman Tree";
    let lengths = numbers_of(&named(rfc, "§4.2.1", &["Literal Value", "Number_of_Bits"], title)?)?;
    let sentence = "The tree depth is {n}, since its longest element uses {n} bits.";
    let [depth, longest] = rfc.numbers::<2>("§4.2.1", sentence)?;
    ensure!(
        depth == longest && lengths.iter().max() == Some(&longest),
        "the longest code has not {longest} bits"
    );
    let to_weight = conversion(&rfc.code("§4.2.1", "if Number_of_Bits == 0")?, "Weight", "Number_of_Bits")?;
    let weights = numbers_of(&named(rfc, "§4.2.1", &["Literal Value", "Weight"], "Table 23: Weights")?)?;
    let again = conversion(&rfc.code("§4.2.1.3", "if Weight > 0")?, "Number_of_Bits", "Weight")?;
    ensure!(again == to_bits, "§4.2.1.3 has another formula than §4.2.1");
    out.put("\n/-- \"Transformation from Weight to Number_of_Bits follows this pseudocode\" (§4.2.1, §4.2.1.3). -/\n");
    let own = "Number_of_Bits";
    out.put(&function_of(own, own, &["Max_Number_of_Bits", "Weight"], &to_bits)?);
    out.put("\n/-- \"The pseudocode to determine Weight\" (§4.2.1). -/\n");
    out.put(&function_of("Weight", "Weight", &["Max_Number_of_Bits", own], &to_weight)?);

    let direct = "headerByte < {n}: The series of weights is compressed using FSE (see below).";
    let [first] = rfc.numbers::<1>("§4.2.1.1", direct)?;
    let sentence = "The length of the FSE-compressed series is equal to headerByte ({n}-{n}).";
    let [zero, last] = rfc.numbers::<2>("§4.2.1.1", sentence)?;
    let [again] = rfc.numbers::<1>("§4.2.1.1", "headerByte >= {n}: This is a direct representation,")?;
    let sentence = "Weight[0] = (Byte[0] >> {n}) Weight[1] = (Byte[0] & {n}), etc.";
    let [shift, mask] = rfc.numbers::<2>("§4.2.1.1", sentence)?;
    let [less] = rfc.numbers::<1>("§4.2.1.1", "Number_of_Symbols = headerByte - {n}.")?;
    let most = rfc.numbers::<3>("§4.2.1.1", "Note that maximum Number_of_Symbols is {n} - {n} = {n}.")?;
    ensure!(
        zero == 0 && last + 1 == first && again == first && most == [255, less, 255 - less],
        "the numbers of weights are others: {last}, {most:?}"
    );
    out.define(
        "directWeights",
        "\"headerByte >= 128: This is a direct representation\" (§4.2.1.1).",
        "Nat",
        first,
    );
    out.define("directWeightsLess", "\"Number_of_Symbols = headerByte - 127\" (§4.2.1.1).", "Nat", less);
    ensure!((shift, mask) == (4, 0xf), "two weights in a byte are others");
    out.define(
        "firstWeight",
        "The first weight of a byte: \"Weight[0] = (Byte[0] >> 4)\" (§4.2.1.1).",
        "Field",
        field(shift, 7),
    );
    out.define(
        "secondWeight",
        "The second one: \"Weight[1] = (Byte[0] & 0xf)\" (§4.2.1.1).",
        "Field",
        field(0, shift - 1),
    );
    let [most_weights] = rfc.numbers::<1>(
        "§4.2.1.2",
        "It's also necessary to know its maximum possible decompressed size, which is {n}, since literal values span from 0 to 255, and the \
         last symbol's Weight is not represented.",
    )?;
    out.define(
        "mostWeights",
        "The \"maximum possible decompressed size\" of the weights (§4.2.1.2).",
        "Nat",
        most_weights,
    );

    let [log] =
        rfc.numbers::<1>("§4.2.1.2", "For a list of Huffman weights, the maximum accuracy log is {n} bits.")?;
    out.define(
        "mostWeightLog",
        "\"For a list of Huffman weights, the maximum accuracy log is 6 bits\" (§4.2.1.2).",
        "Nat",
        log,
    );
    let decoded = numbers_of(&named(rfc, "§4.2.1.3", &["Literal", "Weight"], "Table 24: Decoded Weights")?)?;
    ensure!(
        decoded.starts_with(&weights) && decoded.len() == weights.len() + 1,
        "the weights of tables 23 and 24 differ"
    );
    let head = ["Literal", "Weight", "Number_Of_Bits", "Prefix Codes"];
    let sorted = named(rfc, "§4.2.1.3", &head, "Table 25: Sorting by Weight")?;
    ensure!(sorted.rows.len() == decoded.len(), "table 25 has {} literals", sorted.rows.len());
    let mut codes = BTreeMap::new();
    let mut shown = Vec::new();
    for row in &sorted.rows {
        let (literal, weight, count) = (number(&row[0])?, number(&row[1])?, number(&row[2])?);
        let place = usize::try_from(literal)?;
        ensure!(
            (decoded.get(place), lengths.get(place)) == (Some(&weight), Some(&count)),
            "the literal {literal} is another one in table 25"
        );
        if count == 0 {
            ensure!(row[3] == "N/A", "a literal without bits has the code {}", row[3]);
        } else {
            ensure!(row[3].len() as u64 == count, "the code {} has not {count} bits", row[3]);
            shown.push(format!("({literal}, {})", bits(&row[3])?));
            codes.insert(literal, row[3].clone());
        }
    }
    examples.define(
        "treeWeights",
        "The weights that are listed for the example (§4.2.1, table 23).",
        "List Nat",
        list(&weights, 8),
    );
    examples.define(
        "treeLengths",
        "The Number_of_Bits of each literal value (§4.2.1, table 22).",
        "List Nat",
        list(&lengths, 8),
    );
    examples.define("treeDepth", "\"The tree depth is 4\" (§4.2.1).", "Nat", depth);
    let about = "The prefix codes, sorted by weight (§4.2.1.3, table 25).";
    examples.define("treeCodes", about, "List (Nat × List Nat)", list(&shown, 6));
    stream(rfc, examples, &codes)
}

/// §4.2.2: the literal sequence "0145" by the codes of table 25.
fn stream(rfc: &mut Reading, examples: &mut Module, codes: &BTreeMap<u64, String>) -> Result<()> {
    let literals = rfc
        .says(
            "§4.2.2",
            "For example, if the literal sequence \"{w}\" was encoded using the above prefix code, it would be encoded (in reverse order) as:",
        )?
        .remove(0);
    let table = named(rfc, "§4.2.2", &["Symbol", "Encoding"], "Table 26: Literal Sequence \"0145\"")?;
    let (padding, symbols) = table.rows.split_last().context("no rows")?;
    ensure!(padding[0] == "Padding", "the last row is that of {}", padding[0]);
    let mut own: BTreeMap<u64, String> = BTreeMap::new();
    for row in symbols {
        own.insert(number(&row[0])?, row[1].clone());
    }
    let literals: Vec<u64> =
        literals.chars().map(|digit| number(&digit.to_string())).collect::<Result<_>>()?;
    ensure!(
        own.iter().all(|(symbol, code)| codes.get(symbol) == Some(code)),
        "table 26 has not the codes of table 25"
    );
    // The first symbol is behind the padding in the last byte, and what comes after it is in lower bits and in the bytes before.
    let mut all = padding[1].clone();
    for literal in &literals {
        all += own.get(literal).with_context(|| format!("no code for {literal}"))?;
    }
    ensure!(all.len().is_multiple_of(8), "the stream has {} bits", all.len());
    let written: Vec<_> = all.as_bytes().chunks(8).rev().map(String::from_utf8_lossy).collect();
    let [bytes] = rfc.numbers::<1>("§4.2.2", "This results in the following {n}-byte bitstream:")?;
    ensure!(written.len() as u64 == bytes, "the stream has {} bytes, and not {bytes}", written.len());
    let printed = rfc.paragraph("§4.2.2", &written[0])?.text();
    ensure!(printed.trim() == written.join(" "), "`{}` is not what table 26 gives", printed.trim());
    let apart = rfc.paragraph("§4.2.2", &format!("{}_", &written[0][..4]))?.text().replace('_', "");
    ensure!(apart.trim() == printed.trim(), "the stream with underscores is another one");
    let bytes: Vec<u8> = written.iter().map(|byte| u8::from_str_radix(byte, 2)).collect::<Result<_, _>>()?;
    let about = "The literal sequence \"0145\" and its stream (§4.2.2), with its correction: by the codes of table 25.";
    examples.define(
        "stream",
        about,
        "List UInt8 × List UInt8",
        format!("({}, {})", list(&literals, 8), list(&bytes, 8)),
    );
    Ok(())
}

/// §5.
fn dictionaries(rfc: &mut Reading, out: &mut Module, reserved: (u64, u64)) -> Result<()> {
    let [least] = rfc
        .numbers::<1>("§5", "free of any format restriction, except that they must be at least {n} bytes.")?;
    let head = ["Magic_Number", "Dictionary_ID", "Entropy_Tables", "Content"];
    let parts = named(rfc, "§5", &head, "Table 27: Dictionary General Format")?;
    ensure!(parts.rows.is_empty(), "a dictionary has more than its parts: {:?}", parts.rows);
    let [bytes, value] =
        rfc.numbers::<2>("§5", "Magic_Number: {n} bytes ID, value {n}, little-endian format.")?;
    ensure!(bytes == 4, "the magic number has {bytes} bytes");
    out.define("dictionaryMagic", "The Magic_Number of a dictionary (§5).", "Nat", format!("0x{value:X}"));
    out.define("dictionaryMagicBytes", "How many bytes it has (§5).", "Nat", bytes);
    let [id] = rfc.numbers::<1>("§5", "Dictionary_ID: {n} bytes, stored in little-endian format.")?;
    out.define("dictionaryIdBytes", "How many bytes its Dictionary_ID has (§5).", "Nat", id);
    ensure!(
        reserved_ids(rfc, "§5", "(2^({n}))")? == reserved,
        "§5 reserves other identifiers than §3.1.1.1.3"
    );
    let offsets = "It is finally followed by {n} offset values, populating repeat offsets (instead of using {1,4,8}), stored in order, {n} \
                   bytes little-endian each, for a total of {n} bytes.";
    let [count, each, all] = rfc.numbers::<3>("§5", offsets)?;
    ensure!(count == 3 && all == count * each, "{count} offsets of {each} bytes are not {all}");
    out.define("dictionaryOffsetBytes", "How many bytes each of its three offsets has (§5).", "Nat", each);
    out.define(
        "leastRawDictionary",
        "Dictionaries of raw content \"must be at least 8 bytes\" (§5).",
        "Nat",
        least,
    );
    Ok(())
}

/// §7: what IANA registered. The lines that say who made a registration, or for what, are left out by all of their words.
fn registrations(rfc: &mut Reading, out: &mut Module, magic: u64) -> Result<()> {
    let text = |out: &mut Module, name: &str, about: &str, value: &str| {
        out.define(name, about, "String", format!("\"{value}\""));
    };
    let leave = |rfc: &mut Reading, section: &str, lines: &[&str]| -> Result<()> {
        let why = "a line of a registration that says who made it, or for what";
        lines.iter().try_for_each(|line| rfc.leave(section, line, why))
    };
    let about = rfc.quote("§7.1", &["The 'application/zstd' media type", "The data is a stream of bytes"])?;
    let names = "Type name: {w} Subtype name: {w} Required parameters: N/A Optional parameters: N/A Encoding considerations: binary";
    let of = rfc.says("§7.1", names)?;
    let before = [
        "Security considerations: See Section 8 of RFC 8878.",
        "Interoperability considerations: N/A",
        "Published specification: RFC 8878",
        "Applications which use this media type: anywhere data size is an issue",
    ];
    leave(rfc, "§7.1", &before)?;
    let fragments = rfc.quote("§7.1", &["Fragment identifier considerations: No fragment"])?;
    text(out, "mediaType", &format!("{about}. {fragments}."), &format!("{}/{}", of[0], of[1]));
    leave(rfc, "§7.1", &["Additional information:"])?;
    let values = "Deprecated alias names for this type: N/A Magic number(s): 4 bytes, little-endian format. Value: {n} File extension(s): {w} \
                  Macintosh file type code(s): N/A";
    let values = rfc.says("§7.1", values)?;
    ensure!(number(&values[0])? == magic, "§7.1 has the magic number {}", values[0]);
    text(out, "extension", "The \"File extension(s)\" of the media type (§7.1).", &values[1]);
    let after = [
        "Person & email address to contact for further information: Yann Collet {address}",
        "Intended usage: common",
        "Restrictions on usage: N/A",
        "Author: Murray S. Kucherawy",
        "Change Controller: IETF",
        "Provisional registration: no",
        "For further information: See [ZSTD]",
    ];
    leave(rfc, "§7.1", &after)?;
    let coding = rfc.says("§7.2", "Name: {w} Description: A stream of bytes compressed using the Zstandard protocol Reference: RFC 8878")?;
    ensure!(coding[0] == of[1], "the content coding is `{}`", coding[0]);
    rfc.skip_section("§7.3", "it registers a suffix of media types, which no browser and no Node knows")
}

#[cfg(test)]
mod tests {
    use super::*;
    use rfc_text::pages::Paragraph;

    fn boxed(rows: &[&str]) -> Boxed {
        let widths: Vec<usize> = rows[0].split('|').map(str::len).collect();
        let rule =
            format!("+{}+", widths.iter().map(|width| "-".repeat(width + 2)).collect::<Vec<_>>().join("+"));
        let row = |row: &&str| {
            let cells = row.split('|').zip(&widths).map(|(cell, width)| format!(" {cell:<width$} "));
            format!("|{}|", cells.collect::<Vec<_>>().join("|"))
        };
        let lines = rows.iter().flat_map(|one| [rule.clone(), row(one)]).chain([rule.clone()]);
        Boxed::read(&Paragraph::of(lines.collect())).unwrap()
    }

    /// spec 062 FR11: codes whose lengths leave a gap, or whose first row is another one, are refused.
    #[test]
    fn codes_cover_their_lengths() {
        const ROWS: [&str; 4] = ["Code    |Baseline|Number", "0-1|Code + 3|0", "2|5|1", "3|7|2"];
        assert_eq!(codes(&boxed(&ROWS), 3).unwrap(), [[3, 0], [4, 0], [5, 1], [7, 2]]);
        for (i, row) in [
            (2, "2|6|1"),
            (2, "2|5|2"),
            (3, "9|7|2"),
            (1, "1-2|Code + 3|0"),
            (1, "0-1|Code + 4|0"),
            (1, "0-1|Code + 3|1"),
        ] {
            let mut rows = ROWS;
            rows[i] = row;
            assert!(codes(&boxed(&rows), 3).is_err(), "{row}");
        }
    }

    /// spec 062 FR11: a distribution gives all of its points and no more.
    #[test]
    fn distributions_add_up() {
        let read = |numbers: &str| {
            distribution(&format!("  short d[4] =\n   {{ {numbers},\n    -1\n   }};"), "d", 3).ok()
        };
        assert_eq!(read("4, 0, 3"), Some(vec![4, 0, 3, -1]));
        assert!(
            read("4, 1, 3").is_none()
                && read("4, 3").is_none()
                && distribution("short e[1] = { 8 };", "d", 3).is_err()
        );
    }

    /// spec 062 FR11: the states of a decoding table are all there, and once.
    #[test]
    fn decoding_tables_have_every_state() {
        const ROWS: [&str; 3] = ["State |Symbol|Number|Base", "0|0|4|0", "1|3|5|32"];
        assert_eq!(decoding_table(&boxed(&ROWS), 2).unwrap(), [[0, 4, 0], [3, 5, 32]]);
        assert!(decoding_table(&boxed(&ROWS), 3).is_err());
        assert!(decoding_table(&boxed(&[ROWS[0], ROWS[2]]), 1).is_err());
        assert!(decoding_table(&boxed(&[ROWS[0], "0|0|0|0", ROWS[1], ROWS[2]]), 2).is_err());
    }

    /// spec 062 FR11: pseudocode with two cases, the one for 0 first or last.
    #[test]
    fn conversions_have_two_cases() {
        let first = conversion("  if W == 0\n    N = 0\n  else\n    N = M + 1 - W", "N", "W").unwrap();
        assert_eq!(first, conversion("if W > 0\n N = M + 1 - W\nelse\n N = 0", "N", "W").unwrap());
        assert_eq!(
            function_of("N", "N", &["M", "W"], &first).unwrap(),
            "def N (M W : Nat) : Nat :=\n  if W = 0 then 0 else minus (M + 1) W\n"
        );
        assert!(
            conversion("if W == 0 N = 1 else N = M", "N", "W").is_err()
                && conversion("N = M", "N", "W").is_err()
        );
        assert!(conversion("if W == 0 N = 0 else K = M", "N", "W").is_err());
    }
}
