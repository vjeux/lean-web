//! H.264's specification, a PDF that says its own structure, as blocks like those of AV1's Markdown: `tagged` has its paragraphs, tables and formulas,
//! and here their signs become those of the notation that `read` and `processes` know.
//!
//! - A subscript is a part of a name, `QP_{Y}` as `QP_Y`, or the index of an array: `d_{ij}` as `d[ i ][ j ]`.
//! - `p[ x, y ]` is `p[ x ][ y ]`, and `2^{n}` is `( 1 << ( n ) )`.
//! - `a = b, with x = 0..3` is a loop around `a = b`.
//! - The number of a formula, `(8-58)`, is no part of it.

use std::collections::BTreeMap;

use std::path::Path;

use anyhow::Result;
use pdf_text::Names;
use units::sentences::{Form, Passage};

use crate::families;
use crate::markdown::{Block, Kind, Section, Units};
use crate::marks::{Mark, Marks};
use crate::pdfs::{self, How};
use crate::spec;
use crate::text::{self, Text};
use crate::texts;
use crate::tree::{Expr, Item, Stmt};

/// The file of the text.
const FILE: &str = "h264.pdf";

/// The sentences that are not read, for they ask for nothing.
const PASSED_OVER: &str = include_str!("h264/passed-over.txt");

/// The arrays whose index is a subscript alone: the samples on both sides of an edge, the places along one, and the bins of a string.
const LISTS: &[&str] = &["p", "q", "p′", "q′", "xE", "yE"];

/// H.264's specification, from its directory.
pub fn read(directory: &Path, names: &Names) -> Result<Text> {
    text::read(&spec::H264, sections(directory, names)?)
}

/// Its sections, in the signs of the notation, but for the annexes that no decoder of a browser reaches.
pub fn sections(directory: &Path, names: &Names) -> Result<Vec<Section>> {
    let mut all = pdfs::read(&directory.join(FILE), FILE, How::Scripted, names)?;
    all.retain(|own| !own.number.is_empty() && !own.number.starts_with(['F', 'G', 'H', 'I']));
    let marks = Marks::parse(PASSED_OVER)?;
    for section in &mut all {
        marks.put(section);
        section.blocks.iter_mut().for_each(laid);
        joined(section);
        parted(section);
    }
    Ok(all)
}

/// Sentences that a page ends in their middle: the next paragraph goes on with them.
const CUT: &[(&str, usize)] = &[("8.7", 69), ("8.7", 87)];

/// Sentences that define something by what stands below them, and have another one before them that does something: each is a paragraph of its own.
const PARTED: &[(&str, usize)] = &[("8.2.2", 22), ("8.6.2.2", 8)];

/// Cut a paragraph in two before each of them.
fn parted(section: &mut Section) {
    for (_, unit) in PARTED.iter().filter(|(number, _)| *number == section.number) {
        let is_it = |own: &Block| own.units.as_ref().is_some_and(|own| own.has(*unit) && own.first < *unit);
        let Some(at) = section.blocks.iter().position(is_it) else { continue };
        let mut next = section.blocks[at].clone();
        for (own, is_next) in [(&mut section.blocks[at], false), (&mut next, true)] {
            let Some(units) = &mut own.units else { continue };
            let count = unit - units.first;
            if is_next {
                units.parts.drain(..count);
                units.first = *unit;
            } else {
                units.parts.truncate(count);
            }
            let all = units.first..units.first + units.parts.len();
            units.cases.retain(|own| all.contains(own));
            own.source = units.parts.join(" ");
        }
        section.blocks.insert(at + 1, next);
    }
}

/// Put the two parts of each of them together.
fn joined(section: &mut Section) {
    for (_, unit) in CUT.iter().filter(|(number, _)| *number == section.number) {
        let is_it = |own: &Block| own.units.as_ref().is_some_and(|own| own.has(*unit));
        let Some(at) = section.blocks.iter().position(is_it) else { continue };
        let next = section.blocks[at + 1..].iter().position(|own| own.units.is_some());
        let Some(next) = next.map(|next| at + 1 + next) else { continue };
        let more = section.blocks.remove(next);
        let own = &mut section.blocks[at];
        own.source = format!("{} {}", own.source.trim_end(), more.source);
        if let (Some(units), Some(more)) = (&mut own.units, more.units) {
            units.parts.extend(more.parts);
        }
    }
}

/// The file `h264/passed-over.txt` by the marks of the text, `7.4.3/20 reader`: which sentences this reader passes over, and which only introduce what stands under them. What the
/// Lean is made from has to be here, for marks change without it.
pub fn passed_over(marks: &str) -> String {
    const HEAD: &str = "\
# What of H.264 this reader passes over, by section and unit: a sentence that asks for nothing (`reader`), and one that only introduces what stands under it (`head`).
# `codecs-notation h264 marks` writes it from `spec-data/h264/202606/marks.txt`, and a test holds it to that.
";
    // By section and mark, the units from one to another.
    type Ranges = Vec<(usize, usize)>;
    let mut all: Vec<(&str, &str, Ranges)> = Vec::new();
    for line in marks.lines() {
        let Some((name, mark)) = line.split_once(' ').filter(|(_, mark)| matches!(*mark, "reader" | "head"))
        else {
            continue;
        };
        let Some((section, unit)) = name.split_once('/') else { continue };
        let Ok(unit) = unit.parse::<usize>() else { continue };
        match all.iter_mut().rev().take(2).find(|own| own.0 == section && own.1 == mark) {
            Some((.., ranges)) => match ranges.last_mut() {
                Some((_, last)) if *last + 1 == unit => *last = unit,
                _ => ranges.push((unit, unit)),
            },
            None => all.push((section, mark, vec![(unit, unit)])),
        }
    }
    let lines = all.into_iter().map(|(section, mark, ranges)| {
        let own = ranges.iter().map(|(a, b)| if a == b { a.to_string() } else { format!("{a}-{b}") });
        format!("{section} {} {mark}\n", own.collect::<Vec<_>>().join(","))
    });
    HEAD.to_string() + &lines.collect::<String>()
}

impl Marks {
    /// Take the sentences that are for the reader out of a section, and leave of a head nothing but that it is one.
    fn put(&self, section: &mut Section) {
        let mut passage = Passage::without_convention();
        // The paragraphs of the passage among the blocks, as `texts` counts them.
        let mut blocks = Vec::new();
        for (at, block) in section.blocks.iter().enumerate() {
            let form = match block.kind {
                Kind::Prose | Kind::Note => Form::Prose,
                Kind::Syntax | Kind::Code | Kind::Table | Kind::Picture => Form::Notation,
                // A long heading is counted as a sentence, as `texts` does it.
                Kind::Heading if texts::says_something(&section.title) => {
                    passage.push_at(&section.title, Form::Prose, 0.0);
                    blocks.push(at);
                    continue;
                }
                Kind::Heading | Kind::Caption | Kind::Comment | Kind::Space => continue,
            };
            if !block.source.trim().is_empty() {
                // A point that ends the sentence, printed as small as the script before it, is no part of the script.
                let own = block.source.trim().replace(". }", "}.").replace(".}", "}.");
                passage.push_at(&own, form, block.depth as f64);
                blocks.push(at);
            }
        }
        let mut units: BTreeMap<usize, Units> = BTreeMap::new();
        for (number, (paragraph, place)) in passage.places_of_parts().into_iter().enumerate() {
            let own = &passage.text()[place];

            let dash = if own.starts_with('–') { "– " } else { "" };
            let says = match self.of(&format!("{}/{}", section.number, number + 1)) {
                Some(Mark::Head) => format!("{dash}as follows:"),
                Some(Mark::Reader) => dash.trim().to_string(),
                _ => own.to_string(),
            };
            let to = units.entry(blocks[paragraph]).or_insert(Units::of(number + 1, vec![]));
            if says.ends_with("as follows:") && says != own && has_case(own) {
                to.cases.push(number + 1);
            }
            to.parts.push(says);
        }
        for (at, block) in section.blocks.iter_mut().enumerate() {
            block.units = units.remove(&at);
            if let Some(own) = block.units.as_mut().filter(|_| block.kind == Kind::Prose) {
                block.source = own.parts.join(" ").trim().to_string() + "\n";
                own.parts.iter_mut().for_each(|one| *one = prose(one));
            }
        }
    }
}

/// Whether what a sentence says is for some cases only, behind the number that it may have in a list.
fn has_case(own: &str) -> bool {
    let own = own.trim_start_matches("– ");
    let own = match own.split_once(' ') {
        Some((mark, rest)) if mark.ends_with(['.', ')']) && mark.len() <= 4 => rest,
        _ => own,
    };
    ["If ", "When ", "Otherwise", "While "].iter().any(|word| own.starts_with(word))
}

/// A block in the signs of the notation.
fn laid(own: &mut Block) {
    own.source = match own.kind {
        Kind::Syntax => syntax(&own.source),
        Kind::Code => code(&own.source),
        Kind::Prose => prose(&own.source),
        Kind::Table => table(&own.source),
        _ => return,
    };
}

/// Signs of the notation as C has them: the text puts a space between the parts of some, and has its scripts as `tagged` writes them.
pub fn signs(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(first) = rest.chars().next() {
        let is_script = rest.starts_with("_{") || rest.starts_with("^{");
        if is_script && let Some(end) = rest.find('}') {
            let (own, more) = (rest[2..end].trim(), &rest[end + 1..]);
            if own.is_empty() {
                out.push(' ');
                rest = more;
                continue;
            }
            let mut blank = if rest[2..end].ends_with(' ') { " " } else { "" };
            // What ends the sentence, or stands between two names, can have the size of the script before it.
            let (own, mark) = match own.strip_suffix([',', '.']) {
                Some(short) => (short.trim_end(), &own[own.len() - 1..]),
                None => (own, ""),
            };
            rest = more;
            if first == '^' {
                raise(&mut out, own);
            } else {
                // `c_{ij}^{p}` is the array `c_p`.
                let of = match rest.strip_prefix("^{").and_then(|own| own.split_once('}')) {
                    Some((of, more)) if own.len() == 2 => {
                        rest = more;
                        blank = if of.ends_with(' ') { " " } else { blank };
                        format!("_{}", of.trim())
                    }
                    _ => String::new(),
                };
                out.push_str(&of);
                lower(&mut out, own);
            }
            out.push_str(mark);
            out.push_str(blank);
            continue;
        }
        match first {
            '−' | '–' => out.push('-'),
            '∗' => out.push('*'),
            '“' | '”' => out.push('"'),
            'α' => out.push_str("alpha"),
            'β' => out.push_str("beta"),
            '∆' => out.push_str("delta"),
            'π' => out.push_str("pi"),
            own => out.push(own),
        }
        rest = &rest[first.len_utf8()..];
    }
    for (from, to) in [
        ("= =", "=="),
        ("| |", "||"),
        ("> =", ">="),
        ("< =", "<="),
        ("! =", "!="),
        ("& &", "&&"),
        ("+ +", "++"),
        ("- -", "--"),
    ] {
        out = out.replace(from, to);
    }
    of_blocks(&families::places(&indices(&out.replace('′', "prime"))))
}

/// A power: that of two is a shift, and another one is a function.
fn raise(out: &mut String, own: &str) {
    let before = out.trim_end_matches('2');
    let is_two =
        before.len() + 1 == out.len() && !before.ends_with(|c: char| c.is_alphanumeric() || c == '_');
    if is_two {
        out.pop();
        out.push_str(&format!("( 1 << ( {} ) )", signs(own)));
    } else {
        out.push_str(&format!("_{}", own.replace(',', "_")));
    }
}

/// Names whose two subscripts are the arguments of a function, for the name alone means something else: `A` is the macroblock to the left, too.
const BY_PLACE: &[&str] = &["A"];

/// The arrays of coefficients that 8.6 has for each block of the chroma, and how it says which block: `c_{ij}^{p}( b )` is `c_p[ b ][ i ][ j ]`.
const OF_BLOCKS: (&[&str], &[&str]) = (&["c", "c_p", "c_r"], &["chroma4x4BlkIdx", "j * 2 + i"]);

/// Have the number of a block as the first index of its array.
fn of_blocks(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(at) = rest.find('(') {
        out.push_str(&rest[..at]);
        rest = &rest[at..];
        let inside = rest[1..].split_once(')').map(|(own, more)| (own.trim(), more));
        // `[ i ][ j ]` can stand between the name and the number.
        let end = if out.ends_with(']') {
            out.rmatch_indices('[').nth(1).map_or(out.len(), |(at, _)| at)
        } else {
            out.len()
        };
        let start = out[..end].trim_end_matches(|c: char| c.is_alphanumeric() || c == '_').len();
        match inside.filter(|(own, _)| OF_BLOCKS.0.contains(&&out[start..end]) && OF_BLOCKS.1.contains(own)) {
            Some((own, more)) => {
                out.insert_str(end, &format!("[ {own} ]"));
                rest = more;
            }
            None => {
                out.push('(');
                rest = &rest[1..];
            }
        }
    }
    out + rest
}

/// A subscript: indices, or a part of the name.
fn lower(out: &mut String, own: &str) {
    let is_index = |c: char| matches!(c, 'i'..='k') || c.is_ascii_digit();
    let start = out.trim_end_matches(|c: char| c.is_alphanumeric() || matches!(c, '_' | '′')).len();
    if own.len() == 2 && own.chars().all(is_index) && BY_PLACE.contains(&&out[start..]) {
        let places: Vec<String> = own.chars().map(String::from).collect();
        out.push_str(&format!("_ij( {} )", places.join(", ")));
    } else if own.len() == 2 && own.chars().all(is_index) {
        out.extend(own.chars().map(|c| format!("[ {c} ]")));
    } else if LISTS.contains(&&out[start..]) {
        out.push_str(&format!("[ {own} ]"));
    } else if own.len() == 1 && own.chars().all(|c| c.is_ascii_digit()) {
        // `b1` is a name of its own in the text's table of signs, and not the second of several.
        out.push_str(own);
    } else {
        let parts: Vec<&str> = own.split(',').map(str::trim).collect();
        out.push_str(&format!("_{}", parts.join("_")));
    }
}

/// `p[ x, y ]` as `p[ x ][ y ]`.
fn indices(text: &str) -> String {
    let mut out = String::new();
    // Whether what is open is a bracket.
    let mut open: Vec<char> = Vec::new();
    for c in text.chars() {
        match c {
            '[' | '(' | '{' => open.push(c),
            ']' | ')' | '}' => {
                open.pop();
            }
            ',' if open.last() == Some(&'[') => {
                out.push_str(" ][");
                continue;
            }
            _ => {}
        }
        out.push(c);
    }
    out
}

/// The number of a formula at the end of a line, `(8-58)`: where it begins.
fn numbered(line: &str) -> Option<usize> {
    let own = line.trim_end();
    let at = own.rfind('(')?;
    let (first, second) = own[at + 1..].strip_suffix(')')?.split_once(['-', '–', '−'])?;
    let is_digits = |own: &str| !own.is_empty() && own.bytes().all(|b| b.is_ascii_digit());
    let is_letter = first.len() == 1 && first.starts_with(|c: char| c.is_ascii_uppercase());
    ((is_digits(first) || is_letter) && is_digits(second)).then_some(at)
}

/// A formula or pseudo-code, without the numbers of its lines, and with the numbers for which it holds as loops around it.
fn code(source: &str) -> String {
    // An empty script behind a number is a space with the size of one.
    let source = &source.replace("_{ }", " ").replace("^{ }", " ");
    let line = |own: &str| match numbered(own) {
        Some(at) => own[..at].trim_end().to_string(),
        None => own.trim_end().to_string(),
    };
    let own: String = source.lines().map(|own| line(own) + "\n").collect();
    let own = signs(&own);
    match loops(&own) {
        Some((body, loops)) => format!("{loops}{{\n{}\n}}\n", steps(&body)),
        None => steps(&own),
    }
}

/// Lines of pseudo-code as the notation has them. The text ends some with a point or a semicolon, gives two variables a value in one line, and defines a function by
/// a formula: `F( a, b ) = a + b`. Two that come from one line stay together where that line is all that a condition has under it.
fn steps(source: &str) -> String {
    let mut out = String::new();
    // The line before, whole, when its parentheses go on over the end of it.
    let (mut before, mut whole) = (String::new(), String::new());
    // How many parentheses are open: the head of a loop can go on over the end of a line.
    let mut open = 0;
    for line in source.trim_end().lines() {
        if open <= 0 {
            before = std::mem::take(&mut whole);
        }
        whole.push_str(line);
        open += line.chars().map(|c| i32::from(c == '(') - i32::from(c == ')')).sum::<i32>();
        let own = line.trim_end();
        let own = if open > 0 { own } else { own.trim_end_matches([';', '.']).trim_end() };
        let depth = own.len() - own.trim_start().len();
        let pad = " ".repeat(depth);
        let own = own.trim_start();
        let is_name = |own: &str| own.chars().all(|c| c.is_alphanumeric() || c == '_');
        // `( a, b ) = ( x, y )`
        let pair = own.strip_prefix("( ").and_then(|own| {
            let (to, from) = own.split_once(" ) = ( ")?;
            Some((to, from.strip_suffix(')')?))
        });
        let (begin, end) = if is_bare_head(&before) {
            (format!("{pad}{{\n"), format!("{pad}}}\n"))
        } else {
            (String::new(), String::new())
        };
        if let Some((to, from)) = pair {
            out.push_str(&begin);
            for (to, from) in to.split(", ").zip(from.split(", ")) {
                out.push_str(&format!("{pad}{to} = {}\n", from.trim()));
            }
            out.push_str(&end);
            continue;
        }
        // `a = b = c`
        let parts: Vec<&str> = own.split(" = ").collect();
        if let [first, second, value] = parts[..]
            && is_name(first)
            && is_name(second)
        {
            out.push_str(&format!("{begin}{pad}{first} = {value}\n{pad}{second} = {value}\n{end}"));
            continue;
        }
        out.push_str(&format!("{pad}{own}\n"));
    }
    defined(&out).unwrap_or(out)
}

/// Whether a line only says when the next one is done, and has no brace: `else`, `if( a )`, `for( … )`.
fn is_bare_head(line: &str) -> bool {
    let own = line.trim().trim_start_matches('}').trim_start();
    let is_head = |word: &str| {
        own.strip_prefix(word).is_some_and(|rest| rest.is_empty() || rest.starts_with([' ', '(']))
    };
    ["if", "else", "for", "while"].into_iter().any(is_head) && (own == "else" || own.ends_with(')'))
}

/// `F( a, b ) = v` as a function that gives `v`.
fn defined(own: &str) -> Option<String> {
    let (head, value) = own.split_once(" = ")?;
    let (name, parameters) = head.trim().split_once('(')?;
    let is_name = |own: &str| {
        own.starts_with(|c: char| c.is_ascii_alphabetic())
            && own.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
    };
    let parameters = parameters.strip_suffix(')')?;
    let is_function = is_name(name.trim()) && parameters.split(',').all(|own| is_name(own.trim()));
    is_function.then(|| format!("{}({parameters}) {{\n  return {}\n}}\n", name.trim(), value.trim_end()))
}

/// `a = b, with i, j = 0..3`: what is done, and the loops around it.
fn loops(own: &str) -> Option<(String, String)> {
    // `for i = 0..2, a = b`
    let first = own
        .trim_start()
        .strip_prefix("for ")
        .and_then(|own| own.split_once(", "))
        .filter(|(own, _)| own.contains(".."));
    let (body, ranges) = match first {
        Some((ranges, body)) => (body, ranges),
        None => {
            let at = own.find("with ").filter(|at| own[..*at].ends_with([' ', '\n', ',']))?;
            (&own[..at], &own[at + 5..])
        }
    };
    let body = body.trim_end().trim_end_matches(',').trim_end();
    // What the words around it say, too.
    let ranges = ranges.split(" except ").next().unwrap_or(ranges);
    let mut out = String::new();
    let ranges = ranges.trim().trim_end_matches([',', '.']);
    let mut names: Vec<&str> = Vec::new();
    // `i, j = 0..3`, and `x = 0..7, y = 0..3`.
    let mut rest = ranges;
    while !rest.is_empty() {
        let length = rest.find(|c: char| !(c.is_alphanumeric() || c == '_'))?;
        let (name, more) = rest.split_at(length);
        names.push(name);
        let more = more.trim_start();
        if let Some(more) = more.strip_prefix(',') {
            rest = more.trim_start();
            continue;
        }
        if let Some(more) = more.strip_prefix("and ") {
            rest = more.trim_start();
            continue;
        }
        let (range, more) = match more.strip_prefix('=')?.trim_start() {
            // `i = 0, 1` are all that there are.
            own if own.trim() == "0, 1" => ("0..1", ""),
            own => match own.find(", ").or_else(|| own.find(" and ")) {
                Some(end) => {
                    (&own[..end], own[end..].trim_start_matches([',', ' ']).trim_start_matches("and "))
                }
                None => (own, ""),
            },
        };
        let (from, to) = range.split_once("..")?;
        let to = to.trim_start_matches('.');
        for name in names.drain(..) {
            out.push_str(&format!("for( {name} = {}; {name} <= {}; {name}++ )\n", from.trim(), to.trim()));
        }
        rest = more.trim_start();
    }
    (names.is_empty() && !out.is_empty()).then(|| (body.to_string(), out))
}

/// A table of syntax as AV1's text has one: a bar before each line and before its descriptor, and two `@` before an element.
fn syntax(source: &str) -> String {
    const ELEMENT: &str = concat!("@", "@");
    let mut out = String::new();
    for line in source.lines() {
        let own = line.strip_prefix('|').and_then(|own| own.trim_end().strip_suffix('|')).unwrap_or(line);
        // The signs of `||` stand apart, too: a cell of categories has nothing but digits, and one of descriptors a call.
        let mut cells: Vec<&str> = own.split(" | ").collect();
        let mut how: Vec<&str> = Vec::new();
        while cells.len() > 1 && cells.last().is_some_and(|own| is_descriptor(own) || own.trim().is_empty()) {
            how.extend(cells.pop().map(str::trim).filter(|own| !own.is_empty()));
        }
        while cells.len() > 1 && cells.last().is_some_and(|own| is_category(own)) {
            cells.pop();
        }
        let text = cells.join(" | ");
        let depth = text.len() - text.trim_start().len();
        let text = signs(&without_comments(text.trim())).replace('|', "\\|");
        let pad = " ".repeat(depth);
        how.reverse();
        match how[..] {
            ["Descriptor"] => out.push_str(&format!("| {pad}{text} | **Type**\n")),
            [] => out.push_str(&format!("| {pad}{text} |\n")),
            // By `entropy_coding_mode_flag` it is the one or the other.
            [first, second] => {
                out.push_str(&format!("| {pad}{ELEMENT}{text} | either( {first}, {second} )\n"));
            }
            _ => out.push_str(&format!("| {pad}{ELEMENT}{text} | {}\n", how.join(" "))),
        }
    }
    out
}

/// What a line says without its remarks: `/* … */`.
fn without_comments(own: &str) -> String {
    let mut out = own.to_string();
    while let Some(from) = out.find("/*")
        && let Some(length) = out[from..].find("*/")
    {
        out.replace_range(from..from + length + 2, "");
    }
    out.trim_end().to_string()
}

/// `u(1)`, `ue(v)`, or the head of their column.
fn is_descriptor(own: &str) -> bool {
    let own = own.trim();
    own == "Descriptor"
        || own.split_once('(').is_some_and(|(name, rest)| {
            !name.is_empty()
                && name.len() < 5
                && name.bytes().all(|b| b.is_ascii_lowercase())
                && rest.strip_suffix(')').is_some_and(|own| own.bytes().all(|b| b.is_ascii_alphanumeric()))
        })
}

/// The categories of an element, `2`, `All`, or nothing.
fn is_category(own: &str) -> bool {
    let own = own.trim();
    own.is_empty() || own == "C" || own == "All" || own.bytes().all(|b| b.is_ascii_digit())
}

/// Another table: its cells keep what they say.
fn table(source: &str) -> String {
    let cell = |own: &str| signs(own.trim());
    let line = |own: &str| {
        let own = own.strip_prefix('|').and_then(|own| own.trim_end().strip_suffix('|')).unwrap_or(own);
        format!("| {} |\n", own.split(" | ").map(cell).collect::<Vec<_>>().join(" | "))
    };
    source.lines().map(line).collect()
}

/// A paragraph with its mark as AV1's text has it, and links to the sections that it names.
fn prose(source: &str) -> String {
    let own = source.trim();
    let own = own.strip_prefix(['–', '—']).map_or(own.to_string(), |rest| format!("* {}", rest.trim_start()));
    linked(&families::ranges(&signs(&own))) + "\n"
}

/// `clause 8.2.1` as `[section 8.2.1]`, which is what names a section in this notation.
fn linked(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(at) = rest.find("clause") {
        let more = rest[at + 6..].trim_start();
        let length = more.find(|c: char| !(c.is_ascii_alphanumeric() || c == '.')).unwrap_or(more.len());
        let number = more[..length].trim_end_matches('.');
        let is_number = number.contains(|c: char| c.is_ascii_digit())
            && number
                .split('.')
                .skip(1)
                .all(|own| !own.is_empty() && own.bytes().all(|b| b.is_ascii_digit()));
        out.push_str(&rest[..at]);
        if is_number && rest[at + 6..].starts_with(char::is_whitespace) {
            out.push_str(&format!("[section {number}]"));
            rest = &more[number.len()..];
        } else {
            out.push_str("clause");
            rest = &rest[at + 6..];
        }
    }
    out + rest
}

/// Where the text says what the elements of a syntax table mean.
pub fn semantics(section: &str) -> Option<String> {
    let of = |from: &str, to: &str| {
        let own = section.strip_prefix(from)?;
        (own.is_empty() || own.starts_with('.')).then(|| format!("{to}{own}"))
    };
    of("7.3", "7.4").or_else(|| of("E.1", "E.2")).or_else(|| of("D.1", "D.2"))
}

/// What each element is read with: `u(v)` has as many bits as `bits_of_<element>` says, which the words about the element define, and `ae(v)` is a function
/// for each element, with its indices.
pub fn described(item: &mut Item) {
    let Item::Function(own) = item else { return };
    own.body.iter_mut().for_each(described_step);
}

fn described_step(own: &mut Stmt) {
    match own {
        Stmt::Read(element, how) => {
            let mut indices = Vec::new();
            let mut at = &*element;
            while let Expr::At(array, index) = at {
                indices.insert(0, (**index).clone());
                at = array;
            }
            let Expr::Name(name) = at else { return };
            let name = name.clone();
            if let Some(how) = how {
                *how = read_by(how, &name, &indices);
            }
        }
        Stmt::Block(all) => all.iter_mut().for_each(described_step),
        Stmt::If(_, yes, no) => {
            described_step(yes);
            no.iter_mut().for_each(|one| described_step(one));
        }
        Stmt::While(_, body) | Stmt::DoWhile(body, _) | Stmt::For(_, _, _, body) => described_step(body),
        _ => {}
    }
}

fn read_by(how: &Expr, element: &str, indices: &[Expr]) -> Expr {
    let call = |name: String, all: Vec<Expr>| Expr::Call(name, all);
    let Expr::Call(name, all) = how else { return how.clone() };
    let is_open = all.len() == 1 && all[0] == Expr::Name("v".into());
    match &**name {
        "either" if all.len() == 2 => Expr::Choice(
            Box::new(Expr::Name("entropy_coding_mode_flag".into())),
            Box::new(read_by(&all[1], element, indices)),
            Box::new(read_by(&all[0], element, indices)),
        ),
        // These read so many bits, as they are.
        "u" | "f" | "b" => {
            let bits =
                if is_open { call(format!("bits_of_{element}"), indices.to_vec()) } else { all[0].clone() };
            call("read_bits".into(), vec![bits])
        }
        _ if !is_open => how.clone(),
        "i" => call(name.clone(), vec![call(format!("bits_of_{element}"), indices.to_vec())]),
        "te" => call(name.clone(), vec![call(format!("range_of_{element}"), indices.to_vec())]),
        "ae" | "ce" => call(format!("{name}_{element}"), indices.to_vec()),
        _ => call(name.clone(), vec![]),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::checks::Checks;

    /// spec 068 FR9, FR21: a sentence that a page ends in its middle goes on with the next paragraph, whose units it has then, and no other one does.
    #[test]
    fn cut_sentences_are_joined() {
        let mut own = crate::markdown::section(
            "8.7",
            "Filter",
            "It is shorn with one,\n\ntwo and three.\n\nIt rains.\n",
        );
        for (first, block) in (69..).zip(own.blocks.iter_mut().filter(|own| own.kind == Kind::Prose)) {
            block.units = Some(Units::of(first, vec![block.source.trim().to_string()]));
        }
        let mut other = own.clone();
        joined(&mut own);
        let prose: Vec<&Block> = own.blocks.iter().filter(|own| own.kind == Kind::Prose).collect();
        assert_eq!(prose.len(), 2);
        assert_eq!(prose[0].source.trim(), "It is shorn with one, two and three.");
        assert_eq!(prose[0].units.as_ref().unwrap().parts.len(), 2);
        assert_eq!(prose[1].units.as_ref().unwrap().first, 71);
        other.number = "8.6".into();
        let before = other.clone();
        joined(&mut other);
        assert_eq!(format!("{:?}", other.blocks), format!("{:?}", before.blocks));
    }

    /// spec 068 FR9, FR21: what stands in parentheses behind an array of coefficients is the number of its block, and comes first; `A` with two subscripts is a function (H.264 §8.6.1.1).
    #[test]
    fn blocks_come_before_their_places() {
        assert_eq!(
            signs("c_{ij}^{p}( chroma4x4BlkIdx ) + c( chroma4x4BlkIdx )"),
            "c_p[ chroma4x4BlkIdx ][ i ][ j ] + c[ chroma4x4BlkIdx ]"
        );
        assert_eq!(signs("c_{00}( j * 2 + i ) = A_{00}"), "c[ j * 2 + i ][ 0 ][ 0 ] = A_ij( 0, 0 )");
        // A condition behind a name is none, and neither is another function.
        assert_eq!(signs("c( i ) + Clip1( c_{ij} )"), "c( i ) + Clip1( c[ i ][ j ] )");
    }

    /// spec 068 FR9, FR21: a sentence that defines a function stands apart from the one before it in its paragraph, and each keeps its unit (H.264 §8.2.2).
    #[test]
    fn sentences_that_define_stand_apart() {
        let mut own = crate::markdown::section("8.2.2", "Groups", "Shear. Wash, and count:\n");
        let block = own.blocks.iter_mut().find(|own| own.kind == Kind::Prose).unwrap();
        block.units = Some(Units::of(21, vec!["Shear.".into(), "Wash, and count:".into()]));
        block.units.as_mut().unwrap().cases = vec![22];
        parted(&mut own);
        let prose: Vec<&Block> = own.blocks.iter().filter(|own| own.kind == Kind::Prose).collect();
        let of = |at: usize| (&*prose[at].source, prose[at].units.as_ref().unwrap().first);
        assert_eq!((prose.len(), of(0), of(1)), (2, ("Shear.", 21), ("Wash, and count:", 22)));
        let cases = prose.iter().map(|own| own.units.as_ref().unwrap().cases.len());
        assert_eq!(cases.collect::<Vec<_>>(), [0, 1]);
        let before = format!("{:?}", own.blocks);
        parted(&mut own);
        assert_eq!(before, format!("{:?}", own.blocks));
    }

    /// spec 068 FR9, FR21: two variables that one line gives a value are both given it only where the condition of the line before holds (H.264 §8.2.2.4).
    #[test]
    fn what_one_line_does_stays_under_its_condition() {
        let own =
            steps("if( Rain )\n  Sheep = 1\nelse\n  ( Wool, Milk ) = ( 2, 3 )\n( Hay, Oats ) = ( 4, 5 )\n");
        let under = "else\n  {\n  Wool = 2\n  Milk = 3\n  }\nHay = 4\nOats = 5";
        assert!(own.ends_with(&format!("{under}\n")), "{own}");
        let own = steps("while( Rain &&\n  Wind )\n  Wool = Milk = 0\nHay = Oats = 1\n");
        assert!(own.contains("  {\n  Wool = 0\n  Milk = 0\n  }\nHay = 1\nOats = 1\n"), "{own}");
        // One with a brace has all that stands between it and its end.
        assert!(!steps("else {\n  ( Wool, Milk ) = ( 2, 3 )\n}\n").contains("{\n  {"));
    }

    /// spec 068 FR21: a sentence that is for some cases only says so with its first word, also behind its number in a list.
    #[test]
    fn cases_begin_with_their_word() {
        let all =
            ["If Barn is 7,", "– Otherwise, if", "– Otherwise (Barn is 7),", "1. When Barn", "b) While the"];
        assert!(all.iter().all(|own| has_case(own)));
        let none =
            ["Iffy wool", "The following applies:", "– the wool is that of 1. If", "1. The wool, when"];
        assert!(!none.iter().any(|own| has_case(own)));
    }

    /// spec 068 FR21, spec 003 FR8: what the reader of H.264 passes over is what the marks of the text say, and nothing else.
    #[test]
    fn what_is_passed_over_has_a_mark() {
        let marks = "1/1 reader\n1/2 reader\n1/3 head\n1/4 reader\n1/5 Codecs.H264.ue\n1.1/2 head\n";
        let own = passed_over(marks);
        let lines: Vec<&str> = own.lines().filter(|line| !line.starts_with('#')).collect();
        assert_eq!(lines, ["1 1-2,4 reader", "1 3 head", "1.1 2 head"]);
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../..");
        let marks = std::fs::read_to_string(root.join(spec::H264.data).join("marks.txt")).unwrap();
        assert!(
            passed_over(&marks) == PASSED_OVER,
            "`codecs-notation h264 marks` has to write `h264/passed-over.txt` again, and `cargo xtask gen` the Lean"
        );
    }

    /// spec 068 FR21, spec 006 FR15: a sentence that is asked of a stream has a mark that names the function in which the question stands, and not another one or the one without it.
    #[test]
    fn what_is_asked_is_marked_where_it_stands() {
        let own = Checks::parse(
            "check 1.2 3,4 comb first\n  require( wool )\ncheck 1.2 3 spin last\n  require( yarn )\n",
        );
        let own = own.unwrap();
        let good = "1.2/3 Codecs.H264.Checked.spin\n1.2/4 Codecs.H264.dye, Codecs.H264.Checked.comb\n1.2/5 Codecs.H264.comb\n";
        assert_eq!(own.misplaced(good), Vec::<String>::new());
        let bad = "1.2/3 Codecs.H264.comb\n1.2/4 Codecs.H264.Checked.spin\n";
        assert_eq!(own.misplaced(bad).len(), 2);
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../..");
        let marks = std::fs::read_to_string(root.join(spec::H264.data).join("marks.txt")).unwrap();
        assert_eq!(Checks::parse(spec::H264.checks).unwrap().misplaced(&marks), Vec::<String>::new());
    }
}
