//! H.264's tables: which names its values have, arrays that stand in rows, and variables that a table gives for the values of others. What kind each is says the text's
//! `Spec`, by section and table, for their heads have words.

use std::collections::BTreeMap;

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
        // The rows of a table of levels, each at so many times its number; `1b` is the one that its own flag says, and stands at 9.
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
                let value = cell(row.get(value).context("a short row")?)?.context("no value")?;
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

    fn all_of(kind: &str, rest: &str, source: &str) -> Result<Vec<(String, Vec<i64>)>> {
        let own = Rows {
            section: "7.1".into(),
            tables: vec![1],
            name: "Wool".into(),
            kind: kind.into(),
            rest: rest.split_whitespace().map(str::to_string).collect(),
            line: 1,
        };
        let number = |own: &Expr| {
            let mut signs = Vec::new();
            own.signs(&mut signs);
            signs.concat().parse::<i64>().unwrap_or(1000)
        };
        let all = made(&own, &[&block(source)])?;
        Ok(all.into_iter().map(|(name, own)| (name, own.iter().map(number).collect())).collect())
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
        let one = |source: &str| all_of("levels", "1 2 10", source).map(|own| own[0].1.clone());
        let own = one("| level | wool |\n| 1 | 5 |\n| 1b | 6 |\n| 1.1 | 7 |\n| 2 | 1 800 |\n").unwrap();
        assert_eq!((own.len(), &own[8..13], own[20]), (21, &[-1, 6, 5, 7, -1][..], 1800));
        assert!(one("| level | wool |\n| 1 | 5 |\n| 1.0 | 6 |\n").is_err(), "a level is there twice");
        assert!(one("| level | wool |\n| 1 | - |\n").is_err(), "a level without a number");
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
