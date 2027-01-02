//! The tables of a page by what they say: which describe a structure, and which give numbers a meaning.

use crate::{Named, PLACES, Page, Table};

/// The tables of a page that describe a structure: rows of a type and a name, which can be missing.
pub fn structures(page: &Page) -> Named<(String, String)> {
    let mut found = Named::default();
    for (at, table) in page.tables.iter().enumerate() {
        let columns: Vec<&str> = table.columns.iter().map(String::as_str).collect();
        let has_names = match columns.as_slice() {
            ["Type", "Name" | "Field", ..] => true,
            ["Type", "Description"] => false,
            _ => continue,
        };
        let cell = |row: &Vec<String>, i: usize| row.get(i).cloned().unwrap_or_default();
        let row = |row: &Vec<String>| (cell(row, 0), if has_names { cell(row, 1) } else { String::new() });
        found.add(&table.caption, table.rows.iter().map(row).collect(), at);
    }
    found
}

/// The names that the columns of numbers and of their meanings have. In some tables the numbers are those of bits.
const NUMBERS: [&str; 11] =
    ["Mask", "Hex", "Value", "Class", "Encoding ID", "Platform ID", "ID", "Code", "Bit #", "Bit", "Bit(s)"];
const MEANINGS: [&str; 14] = [
    "Name",
    "Type",
    "C definition",
    "C Definition",
    "C Definition (from windows.h)",
    "Sub-field",
    "Description",
    "Script",
    "Platform name",
    "Meaning",
    "ISO encoding",
    "Custom encoding",
    "Unicode Range",
    "Code Page",
];

/// The tables of a page that give numbers a meaning: rows of the first and the last number, which are most often the
/// same, and what they stand for, in the words of the first sentence.
pub fn values(page: &Page) -> Named<(i64, i64, String)> {
    let mut found = Named::default();
    // An example says where each of its numbers is, by the bytes, which `fonts/examples` compares, or by the number of an entry.
    let is_example = |table: &Table| {
        table.columns.first().is_some_and(|column| [PLACES, "Entry #"].contains(&column.as_str()))
    };
    for (at, table) in page.tables.iter().enumerate().filter(|(_, table)| !is_example(table)) {
        let rows = unnamed(table).or_else(|| named(table)).filter(|rows| !rows.is_empty());
        if let Some(rows) = rows {
            found.add(&table.caption, rows, at);
        }
    }
    found
}

/// The rows of a table whose columns have no names: the first row is in their place.
fn unnamed(table: &Table) -> Option<Vec<(i64, i64, String)>> {
    let is_one = table.columns.len() == 2 && range(&table.columns[0]).is_some();
    is_one.then(|| numbered(std::iter::once(&table.columns).chain(&table.rows), 0, 1))?
}

/// A table that says what some tags name, with nothing else in it. A tag is a number too, that of its four bytes.
pub fn is_of_tags(table: &Table) -> bool {
    table.columns == ["Tag", "Name"]
}

/// The number of a tag: `'cvt '`, or `OS/2` without the marks around it.
fn tag(text: &str) -> Option<i64> {
    let letters = text.strip_prefix('\'').and_then(|text| text.strip_suffix('\'')).unwrap_or(text);
    let is_one = letters.len() == 4 && letters.bytes().all(|b| (0x20..0x7F).contains(&b));
    is_one.then(|| letters.bytes().fold(0, |n, byte| n * 0x100 + i64::from(byte)))
}

/// The rows of a table by the names of its columns.
fn named(table: &Table) -> Option<Vec<(i64, i64, String)>> {
    if is_of_tags(table) {
        let row = |row: &Vec<String>| {
            let code = tag(row.first()?)?;
            Some((code, code, row.get(1)?.clone()))
        };
        return table.rows.iter().map(row).collect();
    }
    // `Platform ID` stands before `Encoding ID` where a table is about the encodings of one platform.
    let number = table.column(&["Mask", "Encoding ID"]).or_else(|| table.column(&NUMBERS))?;
    let meaning = table.column(&MEANINGS)?;
    let rows = numbered(&table.rows, number, meaning)?;
    // An operator of `CFF2` is there in both notations, one byte after the other: `0x0c 0x23` and `12 35`.
    if let Some(decimal) = table.column(&["Dec"]) {
        let same = |(row, (first, ..)): (&Vec<String>, &(i64, i64, String))| {
            let mut bytes = row.get(decimal).map_or("", String::as_str).split([' ', ',']);
            bytes.try_fold(0, |n, byte| Some(n * 0x100 + byte.parse::<i64>().ok()?)) == Some(*first)
        };
        table.rows.iter().zip(&rows).all(same).then_some(())?;
    }
    // A long table can go on beside itself.
    let width = meaning + 1;
    let is_double =
        meaning == number + 1 && table.columns[width..].starts_with(&table.columns[number..width]);
    if !is_double {
        return Some(rows);
    }
    Some([rows, numbered(&table.rows, number + width, meaning + width)?].concat())
}

/// Rows with their numbers, unless one of them has something else there. A row without a number is a heading, or goes on
/// with the one before it.
fn numbered<'a>(
    table: impl IntoIterator<Item = &'a Vec<String>>,
    number: usize,
    meaning: usize,
) -> Option<Vec<(i64, i64, String)>> {
    let mut rows = Vec::new();
    for row in table {
        let text = row.get(number).map_or("", String::as_str);
        if text.is_empty() {
            continue;
        }
        let (first, last) = range(text)?;
        let words = row.get(meaning).map_or("", |text| text.split(". ").next().unwrap_or_default());
        rows.push((first, last, words.trim_end_matches('.').to_string()));
    }
    Some(rows)
}

/// `7`, `0x10`, `-7` or `8 – 15`
fn range(text: &str) -> Option<(i64, i64)> {
    if let Some(one) = parsed(text) {
        return Some((one, one));
    }
    let (first, last) = text.split_once(['-', '–'])?;
    Some((parsed(first)?, parsed(last)?))
}

fn parsed(text: &str) -> Option<i64> {
    match text.trim().strip_prefix("0x") {
        // Two bytes can stand apart: `0x0c 0x23`.
        Some(digits) => i64::from_str_radix(&digits.replace(" 0x", ""), 16).ok(),
        None => text.trim().parse().ok(),
    }
}

/// The tables of a page that have the bytes of an example, by their numbers.
pub fn with_bytes(page: &Page) -> Vec<usize> {
    let is_one = |table: &Table| {
        let first = table.columns.first();
        first.is_some_and(|column| column.eq_ignore_ascii_case("Hex Data") || column == PLACES)
    };
    (0..page.tables.len()).filter(|at| is_one(&page.tables[*at])).collect()
}

/// What a table says of each of its rows after the type and the name.
pub fn descriptions(table: &Table) -> Vec<String> {
    let column = table.column(&["Description"]);
    table.rows.iter().map(|row| column.and_then(|i| row.get(i)).cloned().unwrap_or_default()).collect()
}

/// With how many hexadecimal digits a table writes its numbers, those with the fewest; nothing for one in decimal digits.
pub fn digits(table: &Table) -> Option<usize> {
    let cells =
        table.rows.iter().flatten().filter_map(|cell| cell.split_whitespace().next()?.strip_prefix("0x"));
    cells.map(|digits| digits.chars().take_while(char::is_ascii_hexdigit).count()).min()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn page(text: &str) -> Page {
        crate::page("head", text)
    }

    /// spec 064 FR23: the structures of a page with their captions, and nothing that is none.
    #[test]
    fn a_page_gives_its_structures() {
        let page = page(
            "---\ntitle: x\n---\n# head - Font header table\n\nAll of the font.\n\n\
            | Type | Name | Description |\n| --- | --- | --- |\n| uint16 | majorVersion | Set to 1. |\n\
            | Offset16*or*Offset32 | offsets\u{200b}[*count*\\+1] ^a^ | see [loca](loca) |\n\n\
            ## Records\n\n*TableRecord:*\n\n| Type | Name | Description |\n|---|---|---|\n| Tag | tag | a \\| b |\n\n\
            Another one:\n\n| Type | Field | Description |\n| :--- | --- | --- |\n| uint8 | flags |  |\n\n\
            *TableRecord:*\n\n| Type | Name | Description |\n|---|---|---|\n| Tag | tag | again |\n\n\
            *TableRecord*\n\n| Type | Name |\n|---|---|\n| Tag | other |\n\n\
            | Mask | Name | Description |\n|---|---|---|\n| 0x01 | BOLD |  |\n",
        );
        let row = |a: &str, b: &str| (a.to_string(), b.to_string());
        let found: Vec<_> = structures(&page).0.into_iter().map(|table| (table.name, table.rows)).collect();
        assert_eq!(
            found,
            [
                (
                    String::new(),
                    vec![row("uint16", "majorVersion"), row("Offset16 or Offset32", "offsets[count+1]")]
                ),
                ("TableRecord".into(), vec![row("Tag", "tag")]),
                ("Records".into(), vec![row("uint8", "flags")]),
                ("TableRecord (2)".into(), vec![row("Tag", "other")]),
            ]
        );
    }

    /// spec 064 FR23: numbers with their meanings, by whichever names the columns have, or without names; and no table
    /// whose first column has something else.
    #[test]
    fn a_page_gives_its_values() {
        let page = page(
            "# x\n\n## A\n\n| Mask | Name | Description |\n|---|---|---|\n| 0x00E0 | reserved |  |\n\n\
            ## B\n\n| Value | Name |\n|---|---|\n|  | Modes |\n| 11 | ELEVEN |\n\n\
            ## C\n\n| Platform ID | Encoding ID | Description |\n|---|---|---|\n| 3 | 10 | full |\n\n\
            ## D\n\n| Class | Description |\n|---|---|\n| C | Consonant |\n\n\
            ## E\n\n| Bits | Mask | Description |\n|---|---|---|\n| 0 – 3 | 0x000F | Usage 1.0. Of all. |\n\n\
            ## F\n\n| Bit | Description |\n|---|---|\n| 7 | Seven. |\n| 8-15 | More |\n\n\
            ## G\n\n| ID | Meaning | ID | Meaning |\n|---|---|---|---|\n| 0 | a | 2 | c |\n| 1 | b |  |  |\n\n\
            ## H\n\n| -2 | Thin |\n|---|---|\n| 0 | Book, etc. |\n| 3 – 9 | Bold |\n\n\
            ## I\n\n| R | Text |\n|---|---|\n| 1 | One |\n\n\
            ## J\n\n| Offset/length | Value | Name |\n|---|---|---|\n| 0/4 | 7 | version |\n\n\
            ## K\n\n| Hex | Dec | Name |\n|---|---|---|\n| 0x11 | 17 | a |\n| 0x0c24 | 12,36 | b |\n| 0x0c 0x23 | 12 35 | c |\n\n\
            ## L\n\n| Hex | Dec | Name |\n|---|---|---|\n| 0x11 | 18 | a |\n\n\
            ## M\n\n| Entry # | Value | Description |\n|---|---|---|\n| 0 | 1082 | a height |\n\n\
            ## N\n\n| Tag | Name |\n|---|---|\n| ['abc '](ab) | One. And more |\n| A/2x | Two |\n\n\
            ## O\n\n| Tag | Name |\n|---|---|\n| 'ab' | Too short |\n\n\
            ## P\n\n| Tag | Name | Format |\n|---|---|---|\n| 'abcd' | One | text |\n",
        );
        let rows = |rows: &[(i64, i64, &str)]| -> Vec<(i64, i64, String)> {
            rows.iter().map(|(first, last, name)| (*first, *last, name.to_string())).collect()
        };
        let found: Vec<_> = values(&page).0.into_iter().map(|table| (table.name, table.rows)).collect();
        assert_eq!(
            found,
            [
                ("A".to_string(), rows(&[(0xE0, 0xE0, "reserved")])),
                ("B".to_string(), rows(&[(11, 11, "ELEVEN")])),
                ("C".to_string(), rows(&[(10, 10, "full")])),
                ("E".to_string(), rows(&[(15, 15, "Usage 1.0")])),
                ("F".to_string(), rows(&[(7, 7, "Seven"), (8, 15, "More")])),
                ("G".to_string(), rows(&[(0, 0, "a"), (1, 1, "b"), (2, 2, "c")])),
                ("H".to_string(), rows(&[(-2, -2, "Thin"), (0, 0, "Book, etc"), (3, 9, "Bold")])),
                ("K".to_string(), rows(&[(17, 17, "a"), (0x0C24, 0x0C24, "b"), (0x0C23, 0x0C23, "c")])),
                (
                    "N".to_string(),
                    rows(&[(0x6162_6320, 0x6162_6320, "One. And more"), (0x412F_3278, 0x412F_3278, "Two")])
                ),
            ]
        );
    }
}
