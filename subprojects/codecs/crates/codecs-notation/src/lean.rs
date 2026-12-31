//! Trees as Lean: the terms of `Codecs.Notation.Tree`.

use std::fmt::Write as _;

use anyhow::{Context as _, Result, bail, ensure};

use crate::constants::Cell;
use crate::parse;
use crate::scopes::{Routine, Scope, Variable};
use crate::tree::{Expr, Function, Stmt};

/// How many numbers are in a row of a table (`Values.numbers`).
const ROW: usize = 64;

pub fn text(own: &str) -> String {
    format!("{own:?}")
}

/// What a cell of a printed table says.
pub fn cell(own: &Cell) -> String {
    match own {
        Cell::Blank => ".blank".into(),
        Cell::Number(digits, places) => format!(".number {digits} {places}"),
        Cell::Bits(own) => {
            let value = own.bytes().fold(0u64, |all, bit| all * 2 + u64::from(bit == b'1'));
            format!(".bits {value} {}", own.len())
        }
        Cell::Truth(own) => format!(".truth {own}"),
        Cell::Name(own) => format!(".name {}", text(own)),
    }
}

/// Terms with commas between them.
fn listed(all: impl IntoIterator<Item = Result<String>>) -> Result<String> {
    Ok(format!("[{}]", all.into_iter().collect::<Result<Vec<_>>>()?.join(", ")))
}

fn before(mark: &str) -> Result<&'static str> {
    Ok(match mark {
        "-" => ".minus",
        "!" => ".not",
        "~" => ".flip",
        _ => bail!("`{mark}` before an operand"),
    })
}

fn between(mark: &str) -> Result<&'static str> {
    Ok(match mark {
        "*" => ".times",
        "/" => ".over",
        "%" => ".mod",
        "÷" => ".real",
        "+" => ".plus",
        "-" => ".minus",
        "<<" => ".left",
        ">>" => ".right",
        "<" => ".lt",
        "<=" => ".le",
        ">" => ".gt",
        ">=" => ".ge",
        "==" => ".eq",
        "!=" => ".ne",
        "&" => ".bitAnd",
        "^" => ".bitXor",
        "|" => ".bitOr",
        "&&" => ".and",
        "||" => ".or",
        _ => bail!("`{mark}` between two operands"),
    })
}

fn assign(mark: &str) -> Result<&'static str> {
    Ok(match mark {
        "=" => ".is",
        "+=" => ".plus",
        "-=" => ".minus",
        "*=" => ".times",
        "|=" => ".bitOr",
        "&=" => ".bitAnd",
        "^=" => ".bitXor",
        "<<=" => ".left",
        ">>=" => ".right",
        _ => bail!("`{mark}` for an assignment"),
    })
}

/// A number: `.num 7`, or `.decimal 125 1` for 12.5.
fn number(own: &str) -> Result<String> {
    if let Some(value) = parse::value(own) {
        return Ok(format!(".num {value}"));
    }
    let (whole, part) = own.split_once('.').with_context(|| format!("`{own}` is no number"))?;
    let digits = format!("{whole}{part}");
    let digits = digits.trim_start_matches('0');
    Ok(format!(".decimal {} {}", if digits.is_empty() { "0" } else { digits }, part.len()))
}

impl Expr {
    /// The term, without parentheses around it.
    pub fn lean(&self) -> Result<String> {
        let own = |one: &Expr| -> Result<String> { Ok(format!("({})", one.lean()?)) };
        Ok(match self {
            Expr::Number(value) => number(value)?,
            Expr::Name(name) => format!(".name {}", text(name)),
            Expr::At(array, index) => format!(".at {} {}", own(array)?, own(index)?),
            Expr::Call(name, all) => {
                format!(".call {} {}", text(name), listed(all.iter().map(Expr::lean))?)
            }
            Expr::Paren(inside) => format!(".paren {}", own(inside)?),
            Expr::Before(mark, of) => format!(".before {} {}", before(mark)?, own(of)?),
            Expr::Between(mark, left, right) => {
                format!(".between {} {} {}", between(mark)?, own(left)?, own(right)?)
            }
            Expr::After(of, mark) => format!(".after {} {}", own(of)?, mark == "++"),
            Expr::Choice(condition, yes, no) => {
                format!(".choice {} {} {}", own(condition)?, own(yes)?, own(no)?)
            }
            Expr::List(all, _) => format!(".list {}", listed(all.iter().map(Expr::lean))?),
            Expr::Set(to, value) => format!(".set {} {}", own(to)?, own(value)?),
            Expr::Of(place, _) => bail!("{place} is said of a step that is written as it is"),
            Expr::There(of) => format!(".there {}", own(of)?),
            Expr::Every(of) => format!(".every {}", own(of)?),
        })
    }
}

/// The new line that a statement at this depth begins on.
fn line(depth: usize) -> String {
    format!("\n{}", "  ".repeat(depth))
}

impl Stmt {
    /// The term, whose further lines are at this depth.
    pub fn lean(&self, depth: usize) -> Result<String> {
        let own = |one: &Expr| -> Result<String> { Ok(format!("({})", one.lean()?)) };
        let maybe = |one: &Option<Expr>| -> Result<String> {
            one.as_ref().map_or(Ok("none".to_string()), |one| Ok(format!("(some {})", own(one)?)))
        };
        let below =
            |one: &Stmt| -> Result<String> { Ok(format!("{}({})", line(depth + 1), one.lean(depth + 1)?)) };
        let beside = |one: &Option<Box<Stmt>>| -> Result<String> {
            one.as_ref().map_or(Ok(".skip".to_string()), |one| Ok(format!("({})", one.lean(depth)?)))
        };
        Ok(match self {
            Stmt::Read(element, how) => format!(".read {} {}", own(element)?, maybe(how)?),
            Stmt::Set(to, mark, value) => format!(".assign {} {} {}", own(to)?, assign(mark)?, own(value)?),
            Stmt::Do(of) => format!(".step {}", own(of)?),
            Stmt::Block(all) => format!(".block {}", statements(all, depth + 1)?),
            Stmt::If(condition, yes, no) => {
                let no = no.as_ref().map_or(Ok(" .skip".to_string()), |no| below(no))?;
                format!(".branch {}{}{no}", own(condition)?, below(yes)?)
            }
            Stmt::While(condition, body) => format!(".whileLoop {}{}", own(condition)?, below(body)?),
            Stmt::DoWhile(body, condition) => {
                format!(".doLoop{}{}{}", below(body)?, line(depth + 1), own(condition)?)
            }
            Stmt::For(first, condition, next, body) => {
                format!(".forLoop {} {} {}{}", beside(first)?, own(condition)?, beside(next)?, below(body)?)
            }
            Stmt::Return(value) => format!(".give {}", maybe(value)?),
            Stmt::Break => ".leave".to_string(),
            Stmt::Invoke(process, inputs, outputs) => {
                let outputs = outputs.iter().map(|one| {
                    let name = one.name.as_ref().map_or("none".into(), |name| format!("some {}", text(name)));
                    let to = one.to.lean()?;
                    Ok(format!("{{ name := {name}, to := {to}, merged := {} }}", one.merged))
                });
                let inputs = listed(inputs.iter().map(Expr::lean))?;
                format!(".invoke {} {inputs} {}", text(process), listed(outputs)?)
            }
            Stmt::Require(of) => format!(".require {}", own(of)?),
            Stmt::Forget(of) => format!(".forget {}", own(of)?),
            Stmt::Copy(to, from) => format!(".copy {} {}", own(to)?, own(from)?),
            Stmt::Said(place, all) => format!(".said {} {}", text(place), statements(all, depth + 1)?),
        })
    }
}

/// A list with a line for each statement, at this depth.
pub fn statements(all: &[Stmt], depth: usize) -> Result<String> {
    let own = all.iter().map(|one| Ok(format!("{}{}", line(depth), one.lean(depth)?)));
    Ok(format!("[{}]", own.collect::<Result<Vec<_>>>()?.join(",")))
}

/// A name as an identifier: that of a process can begin with a number, and the function that reads a symbol has a space in its name.
pub fn identifier(name: &str) -> String {
    let is_plain = parse::is_name(name) && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_');
    if is_plain { name.to_string() } else { format!("«{name}»") }
}

/// The definition of a function, called as the text does.
pub fn function(own: &Function, section: &str) -> Result<String> {
    let parameters: Vec<String> = own.parameters.iter().map(|name| text(name)).collect();
    Ok(format!(
        "def {} : Function where\n  name := {}\n  «section» := {}\n  parameters := [{}]\n  body := {}\n",
        identifier(&own.name),
        text(&own.name),
        text(section),
        parameters.join(", "),
        statements(&own.body, 2)?
    ))
}

/// The definition of a table, called as the text does.
pub fn table(name: &str, section: &str, sizes: &[Expr], own: &Expr) -> Result<String> {
    Ok(format!(
        "def {name} : Table where\n  name := {}\n  «section» := {}\n  sizes := {}\n  values := {}\n",
        text(name),
        text(section),
        listed(sizes.iter().map(Expr::lean))?,
        values(own)?
    ))
}

/// Variables, a term of `List Variable`.
pub fn variables(all: &[Variable]) -> String {
    let own: Vec<String> = all.iter().map(|own| format!("⟨{}, {}⟩", text(&own.name), own.levels)).collect();
    format!("[{}]", own.join(", "))
}

/// What the names of a function are, a term of `Routine`. `function` is the name of its definition.
pub fn routine(function: &str, own: &Routine, scope: &Scope) -> Result<String> {
    let parameters: Vec<String> = scope
        .parameters
        .iter()
        .map(|own| {
            let reference = if own.is_reference { ", isReference := true" } else { "" };
            format!(
                "{{ name := {}, levels := {}{reference} }}",
                text(&own.variable.name),
                own.variable.levels
            )
        })
        .collect();
    let outer: Vec<String> =
        scope.outer.iter().map(|(own, all)| format!("({}, {})", text(own), text(all))).collect();
    let outputs: Vec<String> = own.outputs.iter().map(|name| text(name)).collect();
    let gives = scope.gives.map_or("none".to_string(), |levels| format!("some {levels}"));
    let before = match own.first {
        0 => String::new(),
        count => format!(", before := {}", statements(&own.function.body[..count], 2)?),
    };
    Ok(format!(
        "{{ function := {function}, parameters := [{}], locals := {}, outer := [{}], gives := {gives}, outputs := [{}]{before} }}",
        parameters.join(", "),
        variables(&scope.locals),
        outer.join(", "),
        outputs.join(", ")
    ))
}

/// A constant, an item of a list.
pub fn constant(name: &str, section: &str, value: &Expr) -> Result<String> {
    Ok(format!("{{ name := {}, «section» := {}, value := {} }}", text(name), text(section), value.lean()?))
}

/// Rows of rows of numbers, with their sizes; nothing when a part of it is no number or when two rows are not alike.
pub fn numbers(own: &Expr) -> Option<(Vec<usize>, Vec<i128>)> {
    let Expr::List(all, _) = own else {
        let value = match own {
            Expr::Number(own) => i128::try_from(parse::value(own)?).ok()?,
            Expr::Before(mark, of) if mark == "-" => match &**of {
                // `-0`, a leaf of a tree, has a sign that no number has.
                Expr::Number(own) => {
                    Some(-i128::try_from(parse::value(own)?).ok()?).filter(|own| *own != 0)?
                }
                _ => return None,
            },
            _ => return None,
        };
        return Some((vec![], vec![value]));
    };
    let (mut sizes, mut values) = (None, Vec::new());
    for one in all {
        let (own, more) = numbers(one)?;
        if sizes.get_or_insert_with(|| own.clone()) != &own {
            return None;
        }
        values.extend(more);
    }
    let mut all_sizes = vec![all.len()];
    all_sizes.extend(sizes?);
    Some((all_sizes, values))
}

/// What a table holds, a term of `Values`.
pub fn values(own: &Expr) -> Result<String> {
    let Some((sizes, all)) = numbers(own) else { return Ok(format!(".written ({})", own.lean()?)) };
    let least = *all.iter().min().context("a table without numbers")?;
    let greatest = *all.iter().max().context("a table without numbers")?;
    let bits = (greatest - least).checked_ilog2().map_or(1, |log| log as usize + 1);
    ensure!(bits <= 64, "numbers of {bits} bits");
    let mut out = format!(".numbers {sizes:?} {bits} ({least}) [");
    for (at, row) in all.chunks(ROW).enumerate() {
        write!(out, "{}\n    {}", if at > 0 { "," } else { "" }, digits(row, least, bits))?;
    }
    out.push(']');
    Ok(out)
}

/// A row as one number in hexadecimal digits, its first number in the lowest bits.
fn digits(row: &[i128], least: i128, bits: usize) -> String {
    let mut binary = vec![false; row.len() * bits];
    for (at, value) in row.iter().enumerate() {
        let value = value - least;
        for bit in 0..bits {
            binary[at * bits + bit] = value >> bit & 1 == 1;
        }
    }
    let digit = |bits: &[bool]| bits.iter().rev().fold(0, |all, &bit| all * 2 + u32::from(bit));
    let all: String = binary.chunks(4).rev().filter_map(|own| char::from_digit(digit(own), 16)).collect();
    let all = all.trim_start_matches('0');
    format!("0x{}", if all.is_empty() { "0" } else { all })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::signs::{Form, Piece};
    use crate::tree::Item;

    fn item(source: &str) -> Item {
        parse::items(&Piece::cut(source, Form::Code, 1).unwrap().signs).unwrap().remove(0)
    }

    /// spec 068 FR21: every construct of a tree has its term.
    #[test]
    fn trees_are_terms() {
        let Item::Function(own) = item(
            "aa( b, c ) {\n  if ( !b )\n    return\n  else {\n    d[ 0x10 ][ i ]++\n  }\n  for ( ; b < 1.5; b += 2 )\n    break\n  do c = ( -b ) while ( c ? 1 : e( 2, b ) )\n}",
        ) else {
            panic!()
        };
        let lean = "def aa : Function where\n  name := \"aa\"\n  «section» := \"5.1\"\n  parameters := [\"b\", \"c\"]\n  body := [\n    \
            .branch (.before .not (.name \"b\"))\n      (.give none)\n      (.block [\n        .step (.after (.at (.at (.name \"d\") (.num 16)) (.name \"i\")) true)]),\n    \
            .forLoop .skip (.between .lt (.name \"b\") (.decimal 15 1)) (.assign (.name \"b\") .plus (.num 2))\n      (.leave),\n    \
            .doLoop\n      (.assign (.name \"c\") .is (.paren (.before .minus (.name \"b\"))))\n      (.choice (.name \"c\") (.num 1) (.call \"e\" [.num 2, .name \"b\"]))]\n";
        assert_eq!(function(&own, "5.1").unwrap(), lean);
    }

    /// spec 068 FR21: numbers are packed when a table has only these, in rows of one length.
    #[test]
    fn tables_are_packed() {
        let own = |source: &str| {
            let Item::Table(.., own) = item(source) else { panic!("{source}") };
            values(&own).unwrap()
        };
        assert_eq!(
            own("Aa[ 2 ][ 3 ] = { { 1, -2, 3 }, { 0, 4, 5, }, }"),
            ".numbers [2, 3] 3 (-2) [\n    0x3e543]"
        );
        assert_eq!(own("Aa[ 2 ] = { 7, 7 }"), ".numbers [2] 1 (7) [\n    0x0]");
        assert_eq!(own("Aa[ 2 ] = { A, 7 }"), ".written (.list [.name \"A\", .num 7])");
        assert_eq!(own("Aa[ 2 ] = { -0, 7 }"), ".written (.list [.before .minus (.num 0), .num 7])");
        assert_eq!(
            own("Aa[ 2 ] = { { 1, 2 }, { 3 } }"),
            ".written (.list [.list [.num 1, .num 2], .list [.num 3]])"
        );
        let long =
            format!("Aa[ 65 ] = {{ {} }}", (0..65).map(|n| n.to_string()).collect::<Vec<_>>().join(", "));
        assert_eq!(own(&long).matches("0x").count(), 2);
        assert!(own(&long).ends_with(",\n    0x40]"));
    }
}
