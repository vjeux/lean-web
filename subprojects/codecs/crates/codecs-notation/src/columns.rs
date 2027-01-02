//! H.264's tables: which names its values have, arrays that stand in rows, and variables that a table gives for the values of others. What kind each is says the text's
//! `Spec`, by section and table, for their heads have words.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result, bail, ensure};

use crate::constants::{self, Constant};
use crate::markdown::{Block, Kind, Section};
use crate::parse;
use crate::processes::meaning::between;
use crate::readings::{Rows, numbers};
use crate::signs::{Form, Piece};
use crate::tree::{Expr, Function, Stmt};

/// A table by its section and its number there, from 1.
pub type Place = (&'static str, usize);

/// The table at a place.
pub fn table(sections: &[Section], (section, number): Place) -> Result<&Block> {
    let own = sections.iter().find(|own| own.number == section);
    let own = own.with_context(|| format!("no section {section}"))?;
    own.with(&[Kind::Table], number).with_context(|| format!("{section} has no table {number}"))
}

/// The table that is a unit of a section, by its number there.
pub fn block<'a>(sections: &'a [Section], section: &str, number: usize) -> Result<&'a Block> {
    let own = sections.iter().find(|own| own.number == section);
    let own = own.with_context(|| format!("no section {section}"))?;
    own.with(&[Kind::Table], number).with_context(|| format!("{section} has no table {number}"))
}

/// The number that a cell has, or none where it says that there is none.
fn cell(own: &str) -> Result<Option<i64>> {
    let own: String = own.split_whitespace().collect();
    if ["", "-", "na"].contains(&&*own) {
        return Ok(None);
    }
    own.parse().map(Some).with_context(|| format!("`{own}` is no number"))
}

fn list(all: &[i64]) -> Vec<Expr> {
    let number = |own: &i64| match own {
        0.. => Expr::Number(own.to_string()),
        _ => Expr::Before("-".into(), Box::new(Expr::Number(own.unsigned_abs().to_string()))),
    };
    all.iter().map(number).collect()
}

/// The picture that has a unit of its section among its own.
pub fn picture<'a>(sections: &'a [Section], section: &str, unit: usize) -> Result<&'a Block> {
    let own = sections.iter().find(|own| own.number == section);
    let own = own.with_context(|| format!("no section {section}"))?;
    let has_it = |own: &&Block| {
        own.kind == Kind::Picture
            && own.units.as_ref().is_some_and(|all| all.numbered().any(|(number, _)| number == unit))
    };
    own.blocks.iter().find(has_it).with_context(|| format!("{section} has no picture {unit}"))
}

/// The names that a table gives to the values of an element, each with its value and what is added to all of them. A row whose value is no number has none.
pub fn values(block: &Block, value: usize, name: usize, more: usize) -> Result<Vec<(String, Expr)>> {
    let mut all: Vec<(String, Expr)> = Vec::new();
    for row in rows(block) {
        let (Some(value), Some(name)) = (row.get(value - 1), row.get(name - 1)) else { continue };
        let (Ok(Some(value)), true) = (cell(value), is_name(name)) else { continue };
        let own = (name.clone(), Expr::Number((value + more as i64).to_string()));
        // One value has a row for each of two flags.
        if !all.contains(&own) {
            ensure!(all.iter().all(|one| one.0 != own.0), "{} has two values", own.0);
            all.push(own);
        }
    }
    ensure!(!all.is_empty(), "a table without names");
    Ok(all)
}

/// The arrays that tables are, as a line of `readings.txt` says it:
///
/// - `array 1.2 3 Name 1 2`: each value of the second column stands in `Name` at the place that the first one says.
/// - `names 1.2 3 Name 1 2 30`: `Name[ 30 + n ]` is what the second column has in the row of `n` in the first one, a name of a number.
/// - `codes 1.2 3 Name 3 1 2`: the third column has the bits of codes, and the others what each stands for. With `3-5` for the first number it is a code for each of these columns. `Name` is a tree by which they are read bit by bit: the node with
///   the number `n` goes on at `Name[ 2 * n + bit ]`, and a number below 0 there is an end, `-1 - k` that of the code `k`, and `Name_1[ k ]` and `Name_2[ k ]` what the columns have in its row.
/// - `places 1.2 3 Name zig-zag c`: the cells of a row are places `c31` of a square, in the order of a list, and `Name` has for each place, row by row, its number in the list.
/// - `line 1.2 3 Name 1 2 30`: a row has numbers from 30 on, and another one the value for each of them.
///
/// An `array` has -1 at a place for which its table says something else than a number.
pub fn made(own: &Rows, blocks: &[&Block]) -> Result<Vec<(String, Vec<Expr>)>> {
    let name = &own.name;
    let column = |at: usize| -> Result<usize> {
        let own = own.rest.get(at).with_context(|| format!("{name} needs another column"))?;
        own.parse::<usize>().ok().and_then(|own| own.checked_sub(1)).context("no column")
    };
    let rows: Vec<Vec<String>> = blocks.iter().flat_map(|own| rows(own)).collect();
    // A head says no number in its first column.
    let is_row =
        |row: &&Vec<String>, at: usize| row.get(at).is_some_and(|own| matches!(cell(own), Ok(Some(_))));
    match &*own.kind {
        "names" => {
            let (at, value) = (column(0)?, column(1)?);
            let first: i64 = own.rest.get(2).context("the first number")?.parse()?;
            let mut all: Vec<Expr> = Vec::new();
            for row in rows.iter().filter(|row| is_row(row, at)) {
                let place = cell(&row[at])?.context("no place")?;
                let value = row.get(value).context("a short row")?;
                let one = if is_name(value) && value != "na" {
                    Expr::Name(value.clone())
                } else {
                    list(&[cell(value).ok().flatten().unwrap_or(-1)]).remove(0)
                };
                if place + first + 1 == all.len() as i64 {
                    // One value has a row for each of two flags: which of them counts is said by whoever writes the line, for something else has to tell them apart.
                    let is_first = own.rest.get(3).is_some_and(|own| own == "first");
                    ensure!(
                        is_first || all.last() == Some(&one),
                        "{place} has two names, and the line does not say `first`"
                    );
                    continue;
                }
                ensure!(place + first >= all.len() as i64, "{place} stands behind a later one");
                while (all.len() as i64) < place + first {
                    all.extend(list(&[-1]));
                }
                all.push(one);
            }
            Ok(vec![(name.clone(), all)])
        }
        // One row with its numbers, behind the cell that names it.
        "row" => {
            let row = rows.get(column(0)?).context("no such row")?;
            let all: Option<Vec<i64>> = row.iter().skip(1).map(|own| cell(own).ok().flatten()).collect();
            let all = all.filter(|own| !own.is_empty()).context("a row without numbers")?;
            Ok(vec![(name.clone(), list(&all))])
        }
        // A matrix that is drawn: its page has all of its numbers, from the last one to the first, without what stands between them.
        "drawn" => {
            let length: usize = own.rest.first().context("how many digits a number has")?.parse()?;
            let signs = |own: &&Block| own.source.chars().filter(char::is_ascii_digit).collect::<Vec<_>>();
            let digits: Vec<char> = blocks.iter().flat_map(signs).collect();
            // Numbers of other lengths stand apart on their page: then the line says 0 digits.
            let apart = blocks.iter().flat_map(|own| own.source.split(|c: char| !c.is_ascii_digit()));
            ensure!(
                length == 0 || digits.len().is_multiple_of(length),
                "{} digits are no numbers of {length}",
                digits.len()
            );
            let number = |own: &[char]| own.iter().collect::<String>().parse::<i64>();
            let mut all: Vec<i64> = if length == 0 {
                apart.filter(|own| !own.is_empty()).map(str::parse).collect::<Result<_, _>>()?
            } else {
                digits.rchunks(length).map(number).collect::<Result<_, _>>()?
            };
            if length == 0 {
                all.reverse();
            }
            let count: usize = own.rest.get(1).context("how many numbers it has")?.parse()?;
            ensure!(all.len() == count, "the page has {} numbers, and not {count}", all.len());
            Ok(vec![(name.clone(), list(&all))])
        }
        // One of ones and twos, whose page has the signs apart from them, and the numbers from the last one to the first: so many ones and so many signs as it has, however often it is drawn there, and lines that are
        // orthogonal, as those of such a transform are.
        "signs" => {
            let all: Vec<i64> = own.rest.iter().map(|own| own.parse()).collect::<Result<_, _>>()?;
            let size = all.len().isqrt();
            ensure!(
                size * size == all.len() && all.iter().all(|own| (1..=2).contains(&own.abs())),
                "{name} is no square of ones and twos"
            );
            let digits: String = all.iter().rev().map(|own| own.abs().to_string()).collect();
            let page: String =
                blocks.iter().flat_map(|own| own.source.chars()).filter(|c| !c.is_whitespace()).collect();
            ensure!(page.contains(&digits), "the page has no {digits}");
            let of =
                |a: usize, b: usize| (0..size).map(|at| all[size * a + at] * all[size * b + at]).sum::<i64>();
            let is_orthogonal = (0..size).all(|a| (0..size).all(|b| (of(a, b) == 0) == (a != b)));
            ensure!(is_orthogonal, "two lines of {name} are not orthogonal");
            let count = |sign: char| blocks.iter().map(|own| own.source.matches(sign).count()).sum::<usize>();
            let minus = all.iter().filter(|own| **own < 0).count();
            let times = count('−') / minus.max(1);
            ensure!(
                times > 0 && count('−') == times * minus,
                "the page has {} minus signs, and {name} {minus}",
                count('−')
            );
            Ok(vec![(name.clone(), list(&all))])
        }
        // A column with a number in each line: what a cell with a name stands for is said behind it, `width=0`.
        "column" => {
            let at = column(0)?;
            let said: BTreeMap<&str, i64> = own.rest[1..]
                .iter()
                .map(|own| {
                    own.split_once('=').context("`name=number`").and_then(|(a, b)| Ok((a, b.parse()?)))
                })
                .collect::<Result<_>>()?;
            let of = |row: &Vec<String>| -> Result<i64> {
                let own = row.get(at).context("a short row")?;
                let known = said.get(&**own).copied();
                known.map_or_else(|| cell(own)?.context("no number"), Ok)
            };
            // Its first line is the head.
            let all: Vec<i64> = rows.iter().skip(1).map(of).collect::<Result<_>>()?;
            ensure!(!all.is_empty(), "a column without numbers");
            Ok(vec![(name.clone(), list(&all))])
        }
        "array" => {
            let (at, value) = (column(0)?, column(1)?);
            let mut all: BTreeMap<i64, i64> = BTreeMap::new();
            for row in rows.iter().filter(|row| is_row(row, at)) {
                let place = cell(&row[at])?.context("no place")?;
                let value = cell(row.get(value).context("a short row")?).ok().flatten().unwrap_or(-1);
                let old = all.insert(place, value);
                ensure!(old.is_none_or(|old| old == value), "{place} has two values");
            }
            ensure!(all.keys().copied().eq(0..all.len() as i64), "a place without a value");
            Ok(vec![(name.clone(), list(&all.into_values().collect::<Vec<_>>()))])
        }
        // Two numbers `12:11` for each value from 0 on: `Name_1` has the first ones and `Name_2` the others, and 0 stands in both for a value that has a word.
        "ratios" => {
            let (at, value) = (column(0)?, column(1)?);
            let mut all: [Vec<i64>; 2] = [vec![], vec![]];
            for row in rows.iter().filter(|row| is_row(row, at)) {
                // A row with a word behind them is for a value that the word is a name of.
                if cell(&row[at])? != Some(all[0].len() as i64) {
                    break;
                }
                let own = row.get(value).context("a short row")?;
                let (first, second) = match own.split_once(':') {
                    // What stands behind them is a remark.
                    Some((a, b)) => {
                        (a.trim().parse()?, b.split_whitespace().next().context("no number")?.parse()?)
                    }
                    None => (0, 0),
                };
                all[0].push(first);
                all[1].push(second);
            }
            ensure!(all[0].iter().any(|own| *own > 0), "a table without ratios");
            Ok(all.iter().enumerate().map(|(at, own)| (format!("{name}_{}", at + 1), list(own))).collect())
        }
        // The rows of a table of levels, each at so many times its number; `1b` is the one that its own flag says, and stands at 9. A level without a limit has -1, as one that is not there.
        "levels" => {
            let (at, value) = (column(0)?, column(1)?);
            let times: i64 = own.rest.get(2).context("how many times its number")?.parse()?;
            let mut all: BTreeMap<i64, i64> = BTreeMap::new();
            for row in &rows {
                let place = match row.get(at).map(|own| own.trim()) {
                    Some("1b") => 9,
                    Some(own) => {
                        let (whole, tenth) = own.split_once('.').unwrap_or((own, "0"));
                        let (Ok(whole), Ok(tenth)) = (whole.parse::<i64>(), tenth.parse::<i64>()) else {
                            continue;
                        };
                        whole * times + tenth * times / 10
                    }
                    None => continue,
                };
                let value = row.get(value).context("a short row")?;
                let known =
                    own.rest[3..].iter().find_map(|own| own.strip_prefix(&format!("{}=", value.trim())));
                let value = match known {
                    Some(own) => own.parse()?,
                    None => cell(value)?.unwrap_or(-1),
                };
                ensure!(all.insert(place, value).is_none(), "level {place} is there twice");
            }
            let last = all.keys().next_back().copied().context("no level")?;
            let own: Vec<i64> = (0..=last).map(|place| all.get(&place).copied().unwrap_or(-1)).collect();
            Ok(vec![(name.clone(), list(&own))])
        }
        "codes" => {
            // Each column of bits is a code of its own, and the node with its number is where that begins.
            let bits = numbers(own.rest.first().context("the columns of the bits")?)?;
            let columns: Vec<usize> = (1..own.rest.len()).map(column).collect::<Result<_>>()?;
            let mut nodes: Vec<[i64; 2]> = vec![[0; 2]; bits.len()];
            let mut values: Vec<Vec<i64>> = vec![vec![]; columns.len()];
            for row in rows.iter().filter(|row| columns.iter().all(|&at| is_row(row, at))) {
                let number = values[0].len() as i64;
                for (all, &at) in values.iter_mut().zip(&columns) {
                    all.push(cell(&row[at])?.context("no value")?);
                }
                for (root, &column) in bits.iter().enumerate() {
                    let code: String =
                        row.get(column - 1).context("a short row")?.split_whitespace().collect();
                    if code.is_empty() || code == "-" {
                        continue;
                    }
                    let mut at = root;
                    for (place, bit) in code.bytes().enumerate() {
                        ensure!(matches!(bit, b'0' | b'1'), "`{code}` is no code");
                        let bit = usize::from(bit - b'0');
                        if place + 1 == code.len() {
                            ensure!(nodes[at][bit] == 0, "`{code}` begins another code, or is there twice");
                            nodes[at][bit] = -1 - number;
                        } else {
                            if nodes[at][bit] == 0 {
                                nodes.push([0; 2]);
                                nodes[at][bit] = nodes.len() as i64 - 1;
                            }
                            at = usize::try_from(nodes[at][bit])
                                .with_context(|| format!("another code begins `{code}`"))?;
                        }
                    }
                }
            }
            ensure!(!values[0].is_empty(), "a table without codes");
            let mut out = vec![(name.clone(), list(&nodes.concat()))];
            out.extend(values.iter().enumerate().map(|(at, all)| (format!("{name}_{}", at + 1), list(all))));
            Ok(out)
        }
        "places" => {
            let [row, letter] = &own.rest[..] else { bail!("which row, and the letter before the numbers") };
            let mut all = Vec::new();
            for own in rows.iter().filter(|own| own.first() == Some(row)) {
                for cell in &own[1..] {
                    let places = cell.strip_prefix(&**letter).context("no place")?;
                    let digits: Option<Vec<i64>> = places
                        .chars()
                        .filter(|c| c.is_ascii_digit())
                        .map(|c| c.to_digit(10).map(i64::from))
                        .collect();
                    let digits = digits
                        .filter(|own| own.len() == 2)
                        .with_context(|| format!("`{cell}` is no place"))?;
                    all.extend(digits);
                }
            }
            let size = (all.len() as i64 / 2).isqrt();
            ensure!(size > 0 && size * size * 2 == all.len() as i64, "no square");
            let mut at = vec![-1; all.len() / 2];
            for (number, place) in all.chunks(2).enumerate() {
                at[(place[0] * size + place[1]) as usize] = number as i64;
            }
            ensure!(!at.contains(&-1), "a place is there twice");
            Ok(vec![(name.clone(), list(&at))])
        }
        "line" => {
            let (places, values) = (column(0)?, column(1)?);
            let first: i64 = own.rest.get(2).context("the first number")?.parse()?;
            let mut all = Vec::new();
            // A table that goes on in another one has the same rows there.
            for block in blocks {
                let rows = self::rows(block);
                let (places, values) = rows.get(places).zip(rows.get(values)).context("no such rows")?;
                for (place, value) in places.iter().zip(values) {
                    // Its first cells are words.
                    if let (Ok(Some(place)), Ok(Some(value))) = (cell(place), cell(value)) {
                        ensure!(place == first + all.len() as i64, "{place} is not the next one");
                        all.push(value);
                    }
                }
            }
            ensure!(!all.is_empty(), "no numbers");
            Ok(vec![(name.clone(), list(&all))])
        }
        // `contexts 1.2 3,4 Name`: with which values each context begins. The numbers of the contexts stand in the head of a table or in its first column, and the values `m` and `n` for intra slices
        // and for each way to begin. `Name_m` and `Name_n` have four places for each context, and 32767 where the tables have no value. One table among them can list which contexts the slices of each
        // type need, `11..13`: each of them has values, and one with values is listed for some type.
        "contexts" => {
            const NONE: i64 = 32767;
            let mut all: BTreeMap<(i64, i64), [i64; 2]> = BTreeMap::new();
            let mut put = |context: i64, way: i64, at: usize, value: i64| -> Result<()> {
                let own = all.entry((context, way)).or_insert([NONE; 2]);
                ensure!(own[at] == NONE || own[at] == value, "{context} begins with two values");
                own[at] = value;
                Ok(())
            };
            let mut needed: BTreeSet<(i64, i64)> = BTreeSet::new();
            for block in blocks {
                let all: Vec<Vec<String>> = self::rows(block);
                if let Some(heads) = all.iter().position(|row| row.iter().any(|own| own == "P, SP")) {
                    for (at, head) in all[heads].iter().enumerate() {
                        let ways = match &**head {
                            "SI" | "I" => 0..1,
                            "P, SP" | "B" => 1..4,
                            _ => continue,
                        };
                        let cells = all[heads + 1..].iter().filter_map(|row| row.get(at));
                        for own in cells
                            .flat_map(|own| own.split_whitespace())
                            .filter(|own| own.starts_with(|own: char| own.is_ascii_digit()))
                        {
                            let (from, to) = own.split_once("..").unwrap_or((own, own));
                            for context in from.parse::<i64>()?..=to.parse()? {
                                needed.extend(ways.clone().map(|way| (context, way)));
                            }
                        }
                    }
                    continue;
                }
                // A table whose lines are the contexts: two halves of nine columns, and the last line can have one.
                let names = |own: &String| matches!(&**own, "m" | "n");
                if !all.iter().any(|row| row.iter().take(2).any(names)) {
                    let is_line = |row: &&Vec<String>| matches!(cell(&row[0]), Ok(Some(_)));
                    for half in all.iter().filter(is_line).flat_map(|row| row.chunks(9)) {
                        if half.iter().all(String::is_empty) {
                            continue;
                        }
                        let number = |own: &String| cell(own)?.context("no number");
                        let numbers: Vec<i64> = half
                            .iter()
                            .map(number)
                            .collect::<Result<_>>()
                            .with_context(|| half.join(" | "))?;
                        ensure!(numbers.len() == 9, "{}: half a line", half.join(" | "));
                        for (way, pair) in numbers[1..].chunks(2).enumerate() {
                            put(numbers[0], way as i64, 0, pair[0])?;
                            put(numbers[0], way as i64, 1, pair[1])?;
                        }
                    }
                    continue;
                }
                // Or one whose columns are they, with a line for `m` and one for `n`. Behind a number that has no way to begin all are the same.
                let first =
                    all.iter().position(|row| row.iter().any(names)).context("no values of contexts")?;
                let heads = &all[first.checked_sub(1).context("no contexts")?];
                let mut way = None;
                for row in &all[first..] {
                    let at = row.iter().position(names).context("a line without a name")?;
                    if let Some(own) = row[..at].first().filter(|own| !own.is_empty()) {
                        way = Some(if own == "I slices" {
                            0
                        } else {
                            1 + cell(own)?.context("no way to begin")?
                        });
                    }
                    ensure!(
                        row.len() == heads.len(),
                        "a line with {} cells under {}",
                        row.len(),
                        heads.len()
                    );
                    for (head, own) in heads[at + 1..].iter().zip(&row[at + 1..]) {
                        let context = cell(head)?.context("no context")?;
                        if let Some(value) = cell(own)? {
                            let ways = way.map_or(0..4, |own| own..own + 1);
                            ways.into_iter()
                                .try_for_each(|way| put(context, way, usize::from(row[at] == "n"), value))?;
                        }
                    }
                }
            }
            let count = all.keys().next_back().context("no contexts")?.0 + 1;
            let of = |at: usize| -> Vec<i64> {
                let one = |own: i64| all.get(&(own / 4, own % 4)).map_or(NONE, |own| own[at]);
                (0..4 * count).map(one).collect()
            };
            ensure!(all.values().all(|own| !own.contains(&NONE)), "a context with one value");
            // Some have one value for all types, also where only one type needs them.
            let odd = needed.iter().find(|own| !all.contains_key(own));
            ensure!(odd.is_none(), "{odd:?} is listed and has no values");
            let listed: BTreeSet<i64> = needed.iter().map(|own| own.0).collect();
            let odd = all.keys().find(|own| !listed.contains(&own.0));
            ensure!(listed.is_empty() || odd.is_none(), "{odd:?} has values and is not listed");
            Ok(vec![(format!("{name}_m"), list(&of(0))), (format!("{name}_n"), list(&of(1)))])
        }
        // `bins 1.2 3 Name 1 2 P, SP slice`: each line has a value and the bits of its code, a cell for each, and the code begins at the node 0 of a tree as with `codes`. An end is `-1 - value`. Behind
        // the columns of the value and of the first bit stands which part of the table is meant, by the first cell of its first line. `5 to 30` is the end of 5.
        "bins" => {
            let (value, first) = (column(0)?, column(1)?);
            let part = own.rest[2..].join(" ");
            let mut nodes: Vec<[i64; 2]> = vec![[0; 2]];
            let mut is_inside = part.is_empty();
            for row in &rows {
                if !part.is_empty() && row.first().is_some_and(|own| !own.is_empty()) {
                    is_inside = row[0] == part;
                }
                let number =
                    row.get(value).and_then(|own| own.split_whitespace().next()?.parse::<i64>().ok());
                let (Some(number), true) = (number, is_inside) else { continue };
                let code: Vec<&String> = row.iter().skip(first).take_while(|own| !own.is_empty()).collect();
                // A value that no code stands for.
                if code.iter().any(|own| *own == "na") {
                    continue;
                }
                let mut at = 0;
                for (place, bit) in code.iter().enumerate() {
                    let bit: usize = bit.parse().ok().filter(|own| *own < 2).context("no bit")?;
                    if place + 1 == code.len() {
                        ensure!(
                            nodes[at][bit] == 0,
                            "the code of {number} begins another one, or is there twice"
                        );
                        nodes[at][bit] = -1 - number;
                    } else {
                        if nodes[at][bit] == 0 {
                            nodes.push([0; 2]);
                            nodes[at][bit] = nodes.len() as i64 - 1;
                        }
                        at = usize::try_from(nodes[at][bit])
                            .with_context(|| format!("another code begins that of {number}"))?;
                    }
                }
                ensure!(!code.is_empty(), "{number} has no code");
            }
            ensure!(nodes.len() > 1, "no codes");
            Ok(vec![(name.clone(), list(&nodes.concat()))])
        }
        // `increments 1.2 3 Name`: what is added to the offset in the first column for each bin, `Name[ 7 * offset + bin ]`. A context that is said whole is less its offset. Where a clause says it, its
        // number behind the section stands there below 0: -17 is 1.2.1.7 and -2 is 1.2.2. And -1 is no bin.
        "increments" => {
            let own_section = &own.section;
            let behind = |own: &str| -> Result<i64> {
                let number = own.split_whitespace().last().and_then(|own| own.strip_suffix(')'));
                let number = number.and_then(|own| own.strip_prefix(&format!("{own_section}.")));
                let digits: String =
                    number.context("a clause elsewhere")?.chars().filter(|own| *own != '.').collect();
                Ok(-digits.parse::<i64>()?)
            };
            let mut all: BTreeMap<i64, Vec<i64>> = BTreeMap::new();
            for row in &rows {
                let Some(offset) = row.first().and_then(|own| cell(own).ok().flatten()) else { continue };
                ensure!(row.len() == 8, "{offset} has {} bins", row.len() - 1);
                let of = |own: &String| match own.strip_prefix("ctxIdx=") {
                    Some(whole) => Ok(whole.parse::<i64>()? - offset),
                    None if own.contains("(clause") => behind(own),
                    None => Ok(cell(own)?.unwrap_or(-1)),
                };
                let bins: Vec<i64> = row[1..].iter().map(of).collect::<Result<_>>()?;
                ensure!(all.insert(offset, bins).is_none(), "{offset} is there twice");
            }
            let last = *all.keys().next_back().context("no offsets")?;
            let own = (0..=last).flat_map(|own| all.get(&own).cloned().unwrap_or_else(|| vec![-1; 7]));
            Ok(vec![(name.clone(), list(&own.collect::<Vec<_>>()))])
        }
        // `priors 1.2 3 Name`: a table with what each bin is given by one that came before it, `(b3 != 0) ? 5: 6`: six numbers for each line, and the offset goes on from the line above.
        "priors" => {
            let (mut all, mut offset) = (Vec::new(), None);
            for row in &rows {
                let [first, bin, says] = &row[..] else { bail!("a line with {} cells", row.len()) };
                offset = cell(first).unwrap_or(None).or(offset);
                let Ok(Some(bin)) = cell(bin) else { continue };
                let numbers = says.split(|own: char| !own.is_ascii_digit()).filter(|own| !own.is_empty());
                let numbers: Vec<i64> = numbers.map(str::parse).collect::<Result<_, _>>()?;
                let is_read = numbers.len() == 4 && says.contains("!=");
                ensure!(is_read, "`{says}` is no choice by a bin");
                all.extend([offset.context("no offset")?, bin]);
                all.extend(numbers);
            }
            ensure!(!all.is_empty(), "no choices");
            Ok(vec![(name.clone(), list(&all))])
        }
        // `halves 1.2 3 Name 1 2 5`: an `array` in a table that stands in halves of so many columns, beside each other. With `2-5` each place has the numbers of these columns, and its array two indices.
        "halves" => {
            let at = column(0)?;
            let values = numbers(own.rest.get(1).context("which columns")?)?;
            let wide: usize = own.rest.get(2).context("how wide a half is")?.parse()?;
            let mut all: BTreeMap<i64, Vec<i64>> = BTreeMap::new();
            let is_line = |row: &&Vec<String>| matches!(cell(&row[0]), Ok(Some(_)));
            for half in rows.iter().filter(is_line).flat_map(|row| row.chunks(wide)) {
                let Some(Ok(Some(place))) = half.get(at).map(|own| cell(own)) else { continue };
                let of = |column: &usize| {
                    cell(half.get(column - 1).context("a short half")?)?.context("no number")
                };
                let own: Vec<i64> = values.iter().map(of).collect::<Result<_>>()?;
                ensure!(all.insert(place, own).is_none(), "{place} is there twice");
            }
            ensure!(
                !all.is_empty() && all.keys().copied().eq(0..all.len() as i64),
                "a place without a value"
            );
            let one = |own: Vec<i64>| {
                if own.len() == 1 { list(&own).remove(0) } else { Expr::List(list(&own), false) }
            };
            Ok(vec![(name.clone(), all.into_values().map(one).collect())])
        }
        // `lines 1.2 3 Name label places`: the numbers behind each cell with the first label, one line after the other. The next one above with the second label has their places.
        "lines" => {
            let [label, head] = &own.rest[..] else { bail!("which lines, and which have the places") };
            let mut all: Vec<i64> = Vec::new();
            for (at, row) in rows.iter().enumerate().filter(|(_, row)| row.first() == Some(label)) {
                let places = rows[..at].iter().rev().find(|own| own.first() == Some(head));
                let places = places.with_context(|| format!("no line of {head} before"))?;
                ensure!(places.len() == row.len(), "{} numbers in {} places", row.len(), places.len());
                for (place, own) in places.iter().zip(row).skip(1) {
                    ensure!(cell(place)? == Some(all.len() as i64), "{place} is not the next place");
                    all.push(cell(own)?.context("no number")?);
                }
            }
            ensure!(!all.is_empty(), "no lines of {label}");
            Ok(vec![(name.clone(), list(&all))])
        }
        // `offsets 1.2 3 Name 1 4 2-3,5`: what stands in a column for each of these lines, for the first number in it and then for the one behind `suffix:`, -1 where that is none.
        "offsets" => {
            let value = column(0)?;
            let lines = numbers(own.rest.get(1).context("which lines")?)?;
            let mut all = Vec::new();
            for line in lines {
                let own = rows.get(line - 1).and_then(|row| row.get(value)).context("no such line")?;
                let (prefix, suffix) = own.split_once("suffix:").unwrap_or((own, "na"));
                let of = |own: &str| {
                    own.split_whitespace().find_map(|own| own.trim_end_matches(',').parse::<i64>().ok())
                };
                all.extend([of(prefix).unwrap_or(-1), of(suffix).unwrap_or(-1)]);
            }
            Ok(vec![(name.clone(), list(&all))])
        }
        kind => bail!("`{kind}` is nothing that a table can be"),
    }
}

/// The rows of a table. The bar at the end of a line begins no cell.
pub fn rows(block: &Block) -> Vec<Vec<String>> {
    let mut rows = constants::rows(block);
    for row in rows.iter_mut().filter(|row| row.last().is_some_and(String::is_empty)) {
        row.pop();
    }
    rows
}

/// Whether a cell is one name, and not words.
fn is_name(own: &str) -> bool {
    parse::is_name(own) && own.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

pub fn expression(own: &str, line: usize) -> Result<Expr> {
    parse::expression(&Piece::cut(own, Form::Code, line)?.signs)
}

/// The names of the values of an element: which element it is, and for each name all of its values.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Names {
    pub element: String,
    pub values: BTreeMap<String, Vec<Expr>>,
}

/// What a table calls the values of the element in one of its columns, in another one. A cell begins with the name, and what stands behind that is for people.
pub fn names(block: &Block, value: usize, name: usize, is_used: &dyn Fn(&str) -> bool) -> Result<Names> {
    let rows = rows(block);
    let (head, rows) = rows.split_first().context("an empty table")?;
    let element = head.get(value - 1).filter(|own| is_name(own)).context("no element")?.clone();
    let mut values: BTreeMap<String, Vec<Expr>> = BTreeMap::new();
    for row in rows {
        let (Some(value), Some(name)) = (row.get(value - 1), row.get(name - 1)) else { continue };
        let name = name.split_whitespace().next().unwrap_or_default();
        if parse::is_name(name)
            && name.starts_with(|c: char| c.is_ascii_uppercase())
            && is_used(name)
            && parse::value(value).is_some()
        {
            values.entry(name.to_string()).or_default().push(expression(value, block.line)?);
        }
    }
    ensure!(!values.is_empty(), "a table without names");
    Ok(Names { element, values })
}

/// Of tables that say which process each value of an element means: the name, the element and the value.
pub fn modes(sections: &[Section], places: &[Place]) -> Result<Vec<(String, Expr, Expr)>> {
    let mut all = Vec::new();
    for &place in places {
        let block = table(sections, place)?;
        let rows = rows(block);
        let (head, rows) = rows.split_first().context("an empty table")?;
        let element = expression(head.first().context("no element")?, block.line)?;
        for row in rows {
            let [value, name] = &row[..] else { bail!("{}: a row with other cells", place.0) };
            let name = name.split_whitespace().next().context("no name")?;
            all.push((name.to_string(), element.clone(), expression(value, block.line)?));
        }
    }
    Ok(all)
}

/// The constants of such a table: a name with several values has the first one, and what is compared with it is compared with all (`compared`).
pub fn constants(section: &str, table: usize, own: &Names) -> Vec<Constant> {
    let of = |(name, values): (&String, &Vec<Expr>)| Constant {
        name: name.clone(),
        section: section.into(),
        table,
        value: values[0].clone(),
    };
    own.values.iter().map(of).collect()
}

/// A comparison of an element with a name that several of its values have: one of them, or none.
pub fn compared(own: &mut Expr, all: &[Names]) {
    match own {
        Expr::Between(mark, a, b) if matches!(&**mark, "==" | "!=") => {
            let known = match (&**a, &**b) {
                (Expr::Name(element), Expr::Name(name)) => {
                    all.iter().find(|own| own.element == *element).and_then(|own| own.values.get(name))
                }
                _ => None,
            };
            if let Some([_, more @ ..]) = known.map(|own| &own[..])
                && !more.is_empty()
            {
                let (mark, element) = (mark.clone(), (**a).clone());
                let joins = if mark == "==" { "||" } else { "&&" };
                let first = own.clone();
                let every = more.iter().map(|one| between(&mark, element.clone(), one.clone()));
                *own = Expr::Paren(Box::new(every.fold(first, |all, one| between(joins, all, one))));
            }
        }
        Expr::Between(_, a, b) | Expr::At(a, b) | Expr::Set(a, b) => {
            [a, b].into_iter().for_each(|own| compared(own, all))
        }
        Expr::Paren(a) | Expr::Before(_, a) | Expr::After(a, _) | Expr::There(a) | Expr::Every(a) => {
            compared(a, all)
        }
        Expr::Of(_, a) => compared(a, all),
        Expr::Choice(a, b, c) => [a, b, c].into_iter().for_each(|own| compared(own, all)),
        Expr::Call(_, inside) | Expr::List(inside, _) => inside.iter_mut().for_each(|own| compared(own, all)),
        Expr::Number(_) | Expr::Name(_) => {}
    }
}

/// How many rows of the tables of a section are arrays, or parts of one.
pub fn rows_of_arrays(section: &Section) -> usize {
    let own = section.blocks.iter().filter(|block| block.kind == Kind::Table).map(rows);
    own.filter_map(|rows| {
        let (head, rows) = rows.split_first()?;
        let index = head.first().filter(|own| is_name(own))?;
        let is_one =
            |row: &&Vec<String>| row.first().is_some_and(|own| own.ends_with(&format!("[ {index} ]")));
        Some(rows.iter().filter(is_one).count())
    })
    .sum()
}

/// The arrays that stand in the rows of the tables of a section: `| idx | 0 | 1 |` is the head, and `| A[ idx ] | 6 | 13 |` a row. One can go on in the next table.
pub fn arrays(section: &Section) -> Result<Vec<(String, Vec<Expr>)>> {
    let mut all: Vec<(String, BTreeMap<usize, Expr>)> = Vec::new();
    for block in section.blocks.iter().filter(|block| block.kind == Kind::Table) {
        let rows = rows(block);
        let Some((head, rows)) = rows.split_first() else { continue };
        let places: Option<Vec<usize>> = head.iter().skip(1).map(|own| own.parse().ok()).collect();
        let (Some(index), Some(places)) = (head.first().filter(|own| is_name(own)), places) else {
            continue;
        };
        for row in rows {
            let Some(name) = row.first().and_then(|own| own.strip_suffix(&format!("[ {index} ]"))) else {
                continue;
            };
            let at = all.iter().position(|(own, _)| own == name).unwrap_or_else(|| {
                all.push((name.to_string(), BTreeMap::new()));
                all.len() - 1
            });
            for (place, value) in places.iter().zip(&row[1..]) {
                let is_new = all[at].1.insert(*place, expression(value, block.line)?).is_none();
                ensure!(is_new, "{name} has two values at {place}");
            }
        }
    }
    let whole = |(name, values): (String, BTreeMap<usize, Expr>)| {
        ensure!(values.keys().copied().eq(0..values.len()), "{name} has no value in one of its places");
        Ok((name, values.into_values().collect()))
    };
    all.into_iter().map(whole).collect()
}

/// A table that says what variables are for the values of others, which are in its first columns: `count` of them. A variable without a value there has none, and a column
/// whose head is no name is for people.
pub fn chosen(block: &Block, count: usize) -> Result<Stmt> {
    let rows = rows(block);
    let (head, rows) = rows.split_first().context("an empty table")?;
    ensure!(head.len() > count && head[..count].iter().all(|own| is_name(own)), "no such columns");
    let mut chain: Option<Stmt> = None;
    for row in rows.iter().rev() {
        let mut test: Option<Expr> = None;
        for (name, value) in head[..count].iter().zip(row) {
            let own = between("==", Expr::Name(name.clone()), expression(value, block.line)?);
            test = Some(test.map_or(own.clone(), |all| between("&&", all, own)));
        }
        let mut steps = Vec::new();
        for (name, value) in head.iter().zip(row).skip(count).filter(|(name, _)| is_name(name)) {
            let to = Expr::Name(name.clone());
            steps.push(match &**value {
                "-" => Stmt::Forget(to),
                value => Stmt::Set(to, "=".into(), expression(value, block.line)?),
            });
        }
        chain = Some(Stmt::If(test.context("no column")?, Box::new(Stmt::Block(steps)), chain.map(Box::new)));
    }
    chain.context("a table without rows")
}

/// The same for a table on its side, whose columns are the cases: the first `count` rows begin with the names, and the last one has what `to` is then.
pub fn chosen_across(block: &Block, count: usize, to: &str) -> Result<Stmt> {
    let rows = rows(block);
    ensure!(rows.len() == count + 1 && count > 0, "it has {} rows", rows.len());
    let length = rows[0].len();
    ensure!(length > 1 && rows.iter().all(|own| own.len() == length), "its rows have several lengths");
    let mut chain: Option<Stmt> = None;
    for at in (1..length).rev() {
        let mut test: Option<Expr> = None;
        for row in &rows[..count] {
            let own = between("==", expression(&row[0], block.line)?, expression(&row[at], block.line)?);
            test = Some(test.map_or(own.clone(), |all| between("&&", all, own)));
        }
        let step = Stmt::Set(Expr::Name(to.into()), "=".into(), expression(&rows[count][at], block.line)?);
        chain = Some(Stmt::If(test.context("no row")?, Box::new(step), chain.map(Box::new)));
    }
    chain.context("a table without columns")
}

/// What a table decides, as code: a line of it says under which conditions its results hold. The head of a column is what is asked and the cell what it has to be: a value, `0..n - 1`, or `< 0`;
/// under a head that is no expression the cell is the whole condition. An empty cell goes on from the line above as long as nothing stands left of it in its own line, and else asks for nothing.
/// A result is a column, with another name for it where it needs one. An element of an array can be one that isn't there, and then the result isn't there either.
pub fn decided(block: &Block, conditions: &[usize], results: &[(usize, Option<&str>)]) -> Result<String> {
    const MARKS: [&str; 6] = ["<=", ">=", "==", "!=", "<", ">"];
    let rows = rows(block);
    let (head, rows) = rows.split_first().context("an empty table")?;
    let mut above = vec![String::new(); head.len()];
    let mut all: Vec<(String, String)> = Vec::new();
    for row in rows {
        ensure!(row.len() <= head.len(), "a line with {} cells under {}", row.len(), head.len());
        let first = row.iter().position(|own| !own.is_empty()).context("an empty line")?;
        for (at, cell) in above.iter_mut().enumerate().skip(first) {
            *cell = row.get(at).cloned().unwrap_or_default();
        }
        let of = |column: usize| {
            let at = column.checked_sub(1).filter(|at| *at < head.len());
            at.map(|at| (&*head[at], &*above[at])).with_context(|| format!("no column {column}"))
        };
        let mut tests = Vec::new();
        for &column in conditions {
            let (name, cell) = of(column)?;
            let mark = MARKS.iter().find(|own| cell.starts_with(**own));
            tests.extend(match (expression(name, block.line), cell.split_once("..")) {
                _ if cell.is_empty() => None,
                (Err(_), _) => Some(format!("( {cell} )")),
                (Ok(_), Some((from, to))) => Some(format!("{name} >= {from} && {name} <= {to}")),
                (Ok(_), None) if mark.is_some() => Some(format!("{name} {cell}")),
                (Ok(_), None) => Some(format!("{name} == {cell}")),
            });
        }
        ensure!(!tests.is_empty(), "a line that asks for nothing");
        let mut does = String::new();
        for &(column, other) in results {
            let (name, cell) = of(column)?;
            let name = other.unwrap_or(name);
            match cell {
                "" | "na" => {}
                "not available" => does.push_str(&format!("forget( {name} )\n")),
                _ if cell.ends_with(']') => does.push_str(&format!("copy( {name}, {cell} )\n")),
                _ => does.push_str(&format!("{name} = {cell}\n")),
            }
        }
        let test = tests.join(" && ");
        match all.iter().find(|(own, _)| *own == test) {
            Some((_, other)) => ensure!(*other == does, "`{test}` gives two things"),
            None => all.push((test, does)),
        }
    }
    all.retain(|(_, does)| !does.is_empty());
    ensure!(!all.is_empty(), "no line gives anything");
    let all: Vec<String> = all.iter().map(|(test, does)| format!("if ( {test} ) {{\n{does}}}")).collect();
    Ok(all.join(" else ") + "\n")
}

/// A function that calls for each value of an element what a table says: a column has the values, `1`, `16..18`, and another one the calls among its words.
pub fn calls(block: &Block, value: usize, call: usize, name: &str) -> Result<Function> {
    let rows = rows(block);
    let (head, rows) = rows.split_first().context("an empty table")?;
    let element = head.get(value - 1).filter(|own| is_name(own)).context("no element")?;
    let mut chain: Option<Stmt> = None;
    for row in rows.iter().rev() {
        let (Some(value), Some(says)) = (row.get(value - 1), row.get(call - 1)) else { continue };
        let Some(called) =
            says.split_whitespace().find_map(|own| own.strip_suffix("(")).filter(|own| is_name(own))
        else {
            continue;
        };
        let test = between("==", Expr::Name(element.clone()), expression(value, block.line)?);
        let step = Stmt::Do(Expr::Call(called.into(), vec![]));
        chain = Some(Stmt::If(test, Box::new(step), chain.map(Box::new)));
    }
    let body = vec![chain.context("a table without calls")?];
    Ok(Function { name: name.into(), parameters: vec![], body })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn block(source: &str) -> Block {
        Block { kind: Kind::Table, line: 1, depth: 0, source: source.into(), units: None }
    }

    fn signs(own: &Stmt) -> String {
        let mut signs = Vec::new();
        own.signs(&mut signs);
        signs.join(" ")
    }

    /// spec 068 FR9, FR21: a name that two values of an element have is a constant, and a comparison with it is one with both.
    #[test]
    fn values_have_names() {
        let own = names(
            &block(
                "| animal | Its name |\n| 0 | Ewe (a sheep) |\n| 1 | Doe |\n| 2 | Ewe |\n| 3 | reserved |\n",
            ),
            1,
            2,
            &|_| true,
        )
        .unwrap();
        assert_eq!((&*own.element, own.values.len(), own.values["Ewe"].len()), ("animal", 2, 2));
        assert_eq!(constants("7", 1, &own)[1].value, Expr::Number("0".into()));
        let of = |source: &str| {
            let mut one = expression(source, 1).unwrap();
            compared(&mut one, std::slice::from_ref(&own));
            signs(&Stmt::Do(one))
        };
        assert_eq!(of("wool && animal == Ewe"), "wool && ( animal == Ewe || animal == 2 )");
        assert_eq!(of("animal != Ewe"), "( animal != Ewe && animal != 2 )");
        assert_eq!(of("animal == Doe || other == Ewe"), "animal == Doe || other == Ewe");
    }

    /// spec 068 FR9, FR21: an array in rows goes on in the next table, and one with a gap is refused.
    #[test]
    fn arrays_stand_in_rows() {
        let section = |second: &str| {
            let mut own = crate::markdown::section("7.1", "Barns", "");
            own.blocks =
                vec![block("| i | 0 | 1 |\n| Wool[ i ] | 5 | 6 |\n| Horn[ i ] | 1 | 2 |\n"), block(second)];
            arrays(&own)
        };
        let all = section("| i | 2 | 3 |\n| Wool[ i ] | 7 | 8 |\n").unwrap();
        assert_eq!(
            all.iter().map(|(name, own)| (&**name, own.len())).collect::<Vec<_>>(),
            [("Wool", 4), ("Horn", 2)]
        );
        assert!(section("| i | 3 |\n| Wool[ i ] | 7 |\n").is_err());
    }

    fn rows_of(rest: &str) -> Rows {
        let rest = rest.split_whitespace().map(str::to_string).collect();
        Rows { section: "7.1".into(), tables: vec![1], name: "Wool".into(), kind: "".into(), rest, line: 1 }
    }

    fn all_of(kind: &str, rest: &str, source: &str) -> Result<Vec<(String, Vec<i64>)>> {
        let own = Rows { kind: kind.into(), ..rows_of(rest) };
        let number = |own: &Expr| {
            let mut signs = Vec::new();
            own.signs(&mut signs);
            signs.concat().parse::<i64>().unwrap_or(1000)
        };
        let all = made(&own, &[&block(source)])?;
        Ok(all.into_iter().map(|(name, own)| (name, own.iter().map(number).collect())).collect())
    }

    /// spec 068 FR9, FR21: the contexts of CABAC begin with the values of their tables, which have them by lines and by columns (H.264 §9.3.1.1). One that has two values, or one of two, is refused.
    #[test]
    fn contexts_begin_as_their_tables_say() {
        let by_lines = "| ctxIdx | I | x |\n| 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | -8 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 9 |\n";
        let own = all_of("contexts", "", by_lines).unwrap();
        assert_eq!((&*own[0].0, &*own[1].0), ("Wool_m", "Wool_n"));
        assert_eq!(own[0].1, [1, 3, 5, 7, 0, 0, 0, 0]);
        assert_eq!(own[1].1, [2, 4, 6, -8, 0, 0, 0, 9]);
        let odd = format!("{by_lines}| 2 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | | | | | | | | | |\n");
        assert_eq!(
            all_of("contexts", "", &odd).unwrap()[0].1[8..],
            [1, 3, 5, 7],
            "the last line has one half"
        );
        assert!(all_of("contexts", "", &by_lines.replace("| -8 |", "| |")).is_err(), "a context without one");
        let by_columns = "| | | 0 | 1 |\n| I slices | m | na | 3 |\n| | n | na | 4 |\n| 0 | m | 5 | 6 |\n| | n | 7 | 8 |\n";
        let own = all_of("contexts", "", by_columns).unwrap();
        assert_eq!(own[0].1, [32767, 5, 32767, 32767, 3, 6, 32767, 32767]);
        let alike = "| x | c |\n| | 0 | 1 |\n| m | 1 | -2 |\n| n | 3 | 4 |\n";
        assert_eq!(all_of("contexts", "", alike).unwrap()[0].1, [1, 1, 1, 1, -2, -2, -2, -2]);
        assert!(all_of("contexts", "", &by_columns.replace("| | n | 7 | 8 |", "| | n | na | 8 |")).is_err());
        let twice = format!("{by_lines}| 1 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |\n");
        assert!(all_of("contexts", "", &twice).unwrap_err().to_string().contains("two values"));
    }

    /// spec 068 FR9, FR21: the contexts that slices need are listed (H.264 §9.3.1.1, unit 12), and each of them has values, and no other one.
    #[test]
    fn contexts_that_are_listed_have_values() {
        let values = "| | | 0 | 1 |\n| I slices | m | 1 | 2 |\n| | n | 3 | 4 |\n| 0 | m | na | 2 |\n| | n | na | 4 |\n";
        let of = |list: &str| {
            let list = format!("| | SI | I | P, SP | B |\n| wool | {list} |\n");
            let blocks = [&*list, values].map(block);
            let own = made(&Rows { kind: "contexts".into(), ..rows_of("") }, &[&blocks[0], &blocks[1]]);
            own.map(|own| own[0].1.len()).map_err(|why| why.to_string())
        };
        assert_eq!(of("0 | 1 | | "), Ok(8), "1 has more than it needs");
        assert_eq!(of("0..1 | na | | "), Ok(8));
        assert!(of("1 | 1 | | ").unwrap_err().starts_with("Some((0, 0)) has values"));
        assert!(of("0..2 | 1 | | ").unwrap_err().starts_with("Some((2, 0)) is listed"));
        assert!(of("0 | 1 | 1 | ").unwrap_err().starts_with("Some((1, 2)) is listed"), "for P, each way");
    }

    /// spec 068 FR9, FR21: the bins of a value stand in cells, and its part of the table is named (H.264 §9.3.2.5); what is added for each bin is a number, a context, or what a clause says (§9.3.3.1).
    #[test]
    fn bins_and_their_contexts_come_from_cells() {
        let table = "| Slice | Value | Bin |\n| P | 0 (a) | 0 | 1 | |\n| | 1 (b) | na |\n| | 5 to 30 (c) | 1 | | |\n| B | 0 | 0 | | |\n| | 7 | 1 | 0 | |\n| | 8 | 1 | 1 | |\n";
        let of = |rest: &str| all_of("bins", rest, table).unwrap()[0].1.clone();
        assert_eq!(of("2 3 P"), [1, -6, 0, -1], "0 begins the code of 0, and 1 is that of 5");
        assert_eq!(of("2 3 B"), [-1, 1, -8, -9]);
        let twice = "| V | B |\n| 1 | 0 | |\n| 2 | 0 | 1 |\n";
        assert!(all_of("bins", "1 2", twice).is_err(), "one code begins another");
        let table = "| o | b |\n| 1 | 0,1 (clause   7.1.2.10) | ctxIdx=276 | 3 | na | 4 | 4 | 4 |\n";
        let own = all_of("increments", "", table).unwrap();
        assert_eq!(own[0].1[7..], [-210, 275, 3, -1, 4, 4, 4]);
        let halves = "| p | a | p | a |\n| 0 | 5 | 2 | 7 |\n| 1 | 6 | | |\n";
        assert_eq!(all_of("halves", "1 2 2", halves).unwrap()[0].1, [5, 6, 7]);
        assert!(all_of("halves", "1 2 2", "| 0 | 5 | 2 | 7 |\n").is_err(), "no place 1");
        // With several columns each place has a list, and the array two indices.
        let halves = "| p | a | b | p | a | b |\n| 0 | 5 | 6 | 2 | 7 | 8 |\n| 1 | 3 | 4 | | | |\n";
        let own = Rows { kind: "halves".into(), ..rows_of("1 2-3 3") };
        let pair = |a: i64, b: i64| Expr::List(list(&[a, b]), false);
        assert_eq!(made(&own, &[&block(halves)]).unwrap()[0].1, [pair(5, 6), pair(3, 4), pair(7, 8)]);
        let priors = "| o | b | i |\n| 3 | 4 | (b3 !=  0) ? 5: 6 |\n| | 5 | (b1 !=  1) ? 6: 7 |\n";
        let own = all_of("priors", "", priors).unwrap();
        assert_eq!(own[0].1[6..], [3, 5, 1, 1, 6, 7], "the offset is that of the line above");
        let lines = "| p | 0 | 1 |\n| a | 3 | 4 |\n| b | 9 | 9 |\n| p | 2 | 3 |\n| a | 5 | 6 |\n";
        assert_eq!(all_of("lines", "a p", lines).unwrap()[0].1, [3, 4, 5, 6]);
        assert!(all_of("lines", "a b", lines).is_err(), "9 is no place");
        let offsets =
            "| e | o |\n| x | prefix: 4 suffix: na, (uses it) |\n| y | prefix: 73 suffix: 77 |\n| z | 11 |\n";
        assert_eq!(all_of("offsets", "2 2-4", offsets).unwrap()[0].1, [4, -1, 73, 77, 11, -1]);
    }

    /// spec 068 FR9, FR21: a table says by its lines what holds when (H.264's Tables 6-4 and 8-8): a comparison, a range or a value under the head of its column, and a cell that is empty goes on
    /// from the line above, but not when something stands left of it.
    #[test]
    fn tables_decide_by_their_lines() {
        let table = "| w | h( x ) | what else | to | v |\n| < 0 | 1 | | a[ 3 ] | w |\n| | 0 | w % 2 == 0 | a[ 1 ] + 1 | 2*w |\n| | | w % 2 != 0 | b | w |\n| 0..n - 1 | | | not available | na |\n";
        let of = |conditions: &[usize], results: &[(usize, Option<&str>)]| {
            decided(&block(table), conditions, results).map_err(|why| why.to_string())
        };
        assert_eq!(
            of(&[1, 2, 3], &[(4, None), (5, Some("x"))]).unwrap(),
            "if ( w < 0 && h( x ) == 1 ) {\ncopy( to, a[ 3 ] )\nx = w\n} else if ( w < 0 && h( x ) == 0 && ( w % 2 == 0 ) ) {\nto = a[ 1 ] + 1\nx = 2*w\n} \
             else if ( w < 0 && h( x ) == 0 && ( w % 2 != 0 ) ) {\nto = b\nx = w\n} else if ( w >= 0 && w <= n - 1 ) {\nforget( to )\n}\n"
        );
        assert!(of(&[1, 2], &[(4, None)]).unwrap_err().contains("two things"), "the third column decides");
        assert_eq!(of(&[3], &[(5, None)]).unwrap_err(), "a line that asks for nothing");
        assert_eq!(of(&[1], &[(6, None)]).unwrap_err(), "no column 6");
    }

    /// spec 068 FR9, FR21: a row of numbers goes on in the same row of the next table (H.264's Tables 8-16 and 8-17), from the place where it ended.
    #[test]
    fn lines_go_on_in_the_next_table() {
        let own = Rows {
            section: "7.1".into(),
            tables: vec![1, 2],
            name: "Wool".into(),
            kind: "line".into(),
            rest: ["1", "2", "0"].map(str::to_string).to_vec(),
            line: 1,
        };
        let of =
            |second: &str| made(&own, &[&block("| place | 0 | 1 |\n| wool | 5 | 6 |\n"), &block(second)]);
        assert_eq!(of("| place | 2 | 3 |\n| wool | 7 | 8 |\n").unwrap()[0].1, list(&[5, 6, 7, 8]));
        assert!(of("| place | 3 | 4 |\n| wool | 7 | 8 |\n").is_err(), "a place is missing");
        assert!(of("| place | 2 | 3 |\n").is_err(), "the row is missing");
    }

    /// spec 068 FR9, FR21: a table of levels is an array by ten times their numbers, where `1b` has the place 9 and a number that is no level has none (H.264's Table A-1).
    #[test]
    fn levels_stand_at_ten_times_their_numbers() {
        let of = |rest: &str, source: &str| all_of("levels", rest, source).map(|own| own[0].1.clone());
        let one = |source: &str| of("1 2 10", source);
        let own = one("| level | wool |\n| 1 | 5 |\n| 1b | 6 |\n| 1.1 | 7 |\n| 2 | 1 800 |\n").unwrap();
        assert_eq!((own.len(), &own[8..13], own[20]), (21, &[-1, 6, 5, 7, -1][..], 1800));
        assert!(one("| level | wool |\n| 1 | 5 |\n| 1.0 | 6 |\n").is_err(), "a level is there twice");
        assert_eq!(one("| level | wool |\n| 1 | - |\n| 1.1 | 7 |\n").unwrap()[10..], [-1, 7], "no limit");
        assert!(one("| level | wool |\n| 1 | 8x8 |\n").is_err(), "a word that nobody says");
        assert_eq!(of("1 2 10 8x8=8", "| level | wool |\n| 1 | 8x8 |\n").unwrap()[10], 8);
    }

    /// spec 068 FR9, FR21: the arrays that a line of `readings.txt` makes of a table have every place once, and a table that says something twice, or leaves a place out, is refused.
    #[test]
    fn arrays_are_made_of_columns_and_lines() {
        let one =
            |kind: &str, rest: &str, source: &str| all_of(kind, rest, source).map(|own| own[0].1.clone());
        let table = "| place | wool |\n| 0 | 5 |\n| 1 | - |\n| 2 | 7 |\n";
        assert_eq!(one("array", "1 2", table).unwrap(), [5, -1, 7]);
        assert!(one("array", "1 2", "| p | w |\n| 0 | 5 |\n| 2 | 7 |\n").is_err(), "a place without a value");
        assert!(one("array", "1 2", "| p | w |\n| 0 | 5 |\n| 0 | 7 |\n").is_err(), "one with two");
        // A name stands for a constant, and `na` for nothing; the second row of a value is for a flag that is not asked.
        let named = "| type | mode |\n| 0 | Ewe |\n| 0 | Doe |\n| 1 | na |\n";
        assert_eq!(one("names", "1 2 0 first", named).unwrap(), [1000, -1]);
        assert!(
            one("names", "1 2 0", named).is_err(),
            "two names for a value, and nobody says which one counts"
        );
        assert_eq!(one("names", "1 2 0", "| type | mode |\n| 0 | Ewe |\n| 0 | Ewe |\n").unwrap(), [1000]);
        assert!(one("names", "1 2 0", "| type | mode |\n| 0 | Ewe |\n| 1 | Doe |\n| 0 | Doe |\n").is_err());
        assert_eq!(one("names", "1 2 1", "| type | mode |\n| 0 | Ewe |\n").unwrap(), [-1, 1000]);
        assert_eq!(one("column", "2 width=0", "| N | x |\n| A | -1 |\n| B | width |\n").unwrap(), [-1, 0]);
        assert!(one("column", "2", "| N | x |\n| A | width |\n").is_err(), "a name that nobody says");
        assert_eq!(one("line", "1 2 3", "| a | 3 | 4 |\n| b | 9 | 8 |\n").unwrap(), [9, 8]);
        assert!(one("line", "1 2 3", "| a | 3 | 5 |\n| b | 9 | 8 |\n").is_err(), "one is left out");
        let ratios = all_of(
            "ratios",
            "1 2",
            "| n | wool |\n| 0 | No |\n| 1 | 1:1 (\"even\") |\n| 2 | 12:11 |\n| 5 | Ewe |\n",
        );
        assert_eq!(
            ratios.unwrap().into_iter().map(|own| own.1).collect::<Vec<_>>(),
            [[0, 1, 12], [0, 1, 11]]
        );
        assert!(one("ratios", "1 2", "| n | wool |\n| 0 | No |\n").is_err(), "no ratio");
        assert_eq!(one("row", "2", "| a | 3 | -4 |\n| b | 9 | 8 |\n").unwrap(), [9, 8]);
        assert!(one("row", "3", "| a | 3 | 4 |\n| b | 9 | 8 |\n").is_err(), "a row that isn't there");
        assert!(one("row", "1", "| a | 3 | Ewe |\n").is_err(), "a row with a name among its numbers");
        // Where each number of a line stands in a square, row and column behind a letter: the other way round.
        assert_eq!(one("places", "idx c", "| idx | c00 | c10 | c01 | c11 |\n").unwrap(), [0, 2, 1, 3]);
        assert!(one("places", "idx c", "| idx | c00 | c10 | c01 | c01 |\n").is_err(), "a place twice");
    }

    /// spec 068 FR9, FR21: in a table on its side the columns are the cases (H.264 Table 8-12).
    #[test]
    fn cases_stand_in_columns() {
        let own =
            |source: &str, count: usize| chosen_across(&block(source), count, "wool").map(|own| signs(&own));
        assert_eq!(
            own("| hayN | 0 | 1 |\n| oatN | 2 | 3 |\n| fleece | Ewe | Doe |\n", 2).unwrap(),
            "if ( hayN == 0 && oatN == 2 ) wool = Ewe else if ( hayN == 1 && oatN == 3 ) wool = Doe"
        );
        assert!(own("| hayN | 0 | 1 |\n| fleece | Ewe | Doe |\n", 2).is_err(), "a row is missing");
        assert!(own("| hayN | 0 | 1 |\n| fleece | Ewe |\n", 1).is_err(), "a case without a value");
    }

    /// spec 068 FR9, FR21: a table of codes is a tree whose ends are the rows, and codes of which one begins another are refused.
    #[test]
    fn codes_are_trees() {
        let all =
            all_of("codes", "2-3 1", "| wool | a | b |\n| 4 | 1 | 01 |\n| 6 | 0 1 | - |\n| 8 | 00 | 1 |\n")
                .unwrap();
        assert_eq!(all[1], ("Wool_1".to_string(), vec![4, 6, 8]));
        // Go down from the root of a column by the bits of a code: an end is below zero.
        let read = |root: i64, code: &str| {
            code.bytes().fold(root, |at, bit| all[0].1[(2 * at + i64::from(bit - b'0')) as usize])
        };
        let ends: Vec<i64> = [(0, "1"), (0, "01"), (0, "00"), (1, "01"), (1, "1")]
            .iter()
            .map(|(root, code)| all[1].1[(-1 - read(*root, code)) as usize])
            .collect();
        assert_eq!(ends, [4, 6, 8, 4, 8]);
        assert_eq!(read(1, "00"), 0, "a code that the column does not have goes nowhere");
        assert!(all_of("codes", "2 1", "| w | a |\n| 4 | 1 |\n| 6 | 10 |\n").is_err());
        assert!(all_of("codes", "2 1", "| w | a |\n| 4 | 1 |\n| 6 | 1 |\n").is_err());
    }

    /// spec 068 FR9, FR21: the numbers of a matrix that is drawn are the digits of its page, and signs that are typed are held to how many the page has and to lines that are orthogonal.
    #[test]
    fn drawn_matrices_are_those_of_their_page() {
        let one =
            |kind: &str, rest: &str, source: &str| all_of(kind, rest, source).map(|own| own[0].1.clone());
        assert_eq!(one("drawn", "2 3", "] 13 [ 16 10 =").unwrap(), [10, 16, 13]);
        assert!(one("drawn", "2 4", "] 13 [ 16 10 =").is_err(), "it has another count");
        assert!(one("drawn", "2 3", "] 13 [ 16 1 =").is_err(), "digits that are no numbers");
        assert_eq!(one("drawn", "0 3", "] 7 130 [ 16 w").unwrap(), [16, 130, 7], "numbers that stand apart");
        assert!(one("drawn", "0 2", "] 7 130 [ 16 w").is_err(), "it has another count");
        assert_eq!(one("signs", "1 1 1 -1", "[ 11 11 ] −").unwrap(), [1, 1, 1, -1]);
        assert_eq!(one("signs", "2 1 1 -2", "[ 21 12 ] −").unwrap(), [2, 1, 1, -2], "with twos");
        assert!(one("signs", "1 2 2 -1", "[ 21 12 ] −").is_err(), "the page has them elsewhere");
        assert!(one("signs", "1 1 1 -1", "[ 11 11 ] − − − [ 1 ]").is_ok(), "it is drawn three times");
        assert!(one("signs", "1 1 1 1", "[ 11 11 ] −").is_err(), "lines that are not orthogonal");
        assert!(one("signs", "-1 -1 -1 1", "[ 11 11 ] − −").is_err(), "more signs than the page has");
    }

    /// spec 068 FR9, FR21: the values of a type have names, and more is added to those of another kind of slices; a table says which process each value means.
    #[test]
    fn values_and_processes_have_names() {
        let own = values(
            &block("| type | name |\n| 0 | Ewe |\n| 0 | Ewe |\n| 1 | Doe |\n| 2 | a word |\n"),
            1,
            2,
            100,
        )
        .unwrap();
        let own: Vec<(&str, String)> =
            own.iter().map(|(name, own)| (&**name, signs(&Stmt::Do(own.clone())))).collect();
        assert_eq!(own, [("Ewe", "100".to_string()), ("Doe", "101".to_string())]);
        let two = block("| type | name |\n| 0 | Ewe |\n| 1 | Ewe |\n");
        assert!(values(&two, 1, 2, 0).is_err(), "a name with two values is no constant");
        let mut barn = crate::markdown::section("7.1", "Barns", "");
        barn.blocks = vec![block("| mode[ i ] | name |\n| 0 | Shear (it is cut) |\n| 1 | Wash |\n")];
        let all = modes(std::slice::from_ref(&barn), &[("7.1", 1)]).unwrap();
        let all: Vec<(&str, String, String)> = all
            .iter()
            .map(|(name, of, is)| (&**name, signs(&Stmt::Do(of.clone())), signs(&Stmt::Do(is.clone()))))
            .collect();
        assert_eq!(
            all,
            [("Shear", "mode [ i ]".into(), "0".into()), ("Wash", "mode [ i ]".into(), "1".into())]
        );
    }

    /// spec 068 FR9, FR21: a table gives variables for the values of others, and none where it has a dash.
    #[test]
    fn variables_are_chosen_by_others() {
        let own =
            chosen(&block("| a | b | For people | Wool |\n| 0 | 1 | one | 7 |\n| 1 | 1 | two | - |\n"), 2)
                .unwrap();
        assert_eq!(
            signs(&own),
            "if ( a == 0 && b == 1 ) { Wool = 7 } else if ( a == 1 && b == 1 ) { forget Wool }"
        );
    }
}
