//! Lines about every built-in function (spec 004 FR6): `builtins.txt` has for each the kinds of its operands, and for each kind the ways to write one. At first every operand goes through all of its ways, while
//! the others keep to the first one that they have; behind these come lines in which all of them are taken by chance. What a line does with its call is in `builtins.js`.

use std::collections::BTreeMap;

use anyhow::{Result, bail, ensure};
use numbers::Random;

const TABLE: &str = include_str!("builtins.txt");

/// A row for one function, or for another thing that a program can write.
struct Row {
    /// The texts between the operands that have several ways, one more than there are of these.
    texts: Vec<String>,
    /// The kinds of these operands.
    kinds: Vec<Kind>,
}

/// An operand: one of a kind, or the one of this kind that stands before it once more.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Kind {
    One(String),
    Again(String),
}

impl Kind {
    fn name(&self) -> &String {
        match self {
            Kind::One(name) | Kind::Again(name) => name,
        }
    }
}

pub struct Table {
    /// The ways to write an operand of a kind. One can have operands itself.
    ways: BTreeMap<String, Vec<Row>>,
    rows: Vec<Row>,
    /// Which row the lines begin that go through the ways of its operands, and the number of all these lines.
    first: Vec<usize>,
    kept: usize,
}

/// The texts that one with `{a,b}` stands for. In what is no path, the braces of an object have a space behind them.
fn expanded(text: &str, is_path: bool) -> Vec<String> {
    let is_list = |inside: &str| inside.contains(',') && (is_path || !inside.contains(' '));
    let open = text.match_indices('{').find_map(|(at, _)| {
        let inside = &text[at + 1..];
        let inside = &inside[..inside.find('}')?];
        is_list(inside).then_some((at, inside))
    });
    let Some((at, inside)) = open else { return vec![text.to_string()] };
    let (before, after) = (&text[..at], &text[at + inside.len() + 2..]);
    inside.split(',').flat_map(|one| expanded(&format!("{before}{one}{after}"), is_path)).collect()
}

/// A text with the kinds of its operands taken out. `$1` and `${` are the program's own.
fn row(text: &str) -> Row {
    let (mut texts, mut kinds, mut rest) = (vec![String::new()], Vec::new(), text);
    while let Some(at) = rest.find('$') {
        let after = &rest[at + 1..];
        let (after, is_again) = after.strip_prefix('=').map_or((after, false), |after| (after, true));
        let end = after.find(|c: char| !c.is_ascii_lowercase()).unwrap_or(after.len());
        let last = texts.last_mut().expect("there is always one");
        if end == 0 {
            *last += &rest[..=at];
        } else {
            *last += &rest[..at];
            let name = after[..end].to_string();
            kinds.push(if is_again { Kind::Again(name) } else { Kind::One(name) });
            texts.push(String::new());
        }
        rest = &after[end..];
    }
    *texts.last_mut().expect("there is always one") += rest;
    Row { texts, kinds }
}

impl Table {
    pub fn load() -> Result<Table> {
        Table::read(TABLE)
    }

    fn read(text: &str) -> Result<Table> {
        let mut ways: BTreeMap<String, Vec<Row>> = BTreeMap::new();
        let mut rows = Vec::new();
        for line in text.lines().filter(|line| !line.is_empty() && !line.starts_with('#')) {
            // A way can be to write nothing.
            let (word, rest) = line.split_once(' ').unwrap_or((line, ""));
            if let "on" | "new" = word {
                let (names, operands) = rest.split_once(": ").unwrap_or((rest, ""));
                let call = if word == "on" { "on" } else { "make" };
                for path in expanded(names, true) {
                    let operands = if operands.is_empty() { String::new() } else { format!(", {operands}") };
                    rows.extend(
                        expanded(&format!("{call}('{path}'{operands})"), false).iter().map(|one| row(one)),
                    );
                }
            } else if word == "line" {
                rows.extend(expanded(rest, false).iter().map(|one| row(one)));
            } else {
                ways.entry(word.to_string()).or_default().push(row(rest));
            }
        }
        for one in rows.iter().chain(ways.values().flatten()) {
            for (at, kind) in one.kinds.iter().enumerate() {
                let name = kind.name();
                ensure!(ways.contains_key(name), "nothing says how a `{name}` is written");
                let is_there = one.kinds[..at].contains(&Kind::One(name.clone()));
                ensure!(*kind == Kind::One(name.clone()) || is_there, "no `{name}` stands before `$={name}`");
            }
        }
        if let Some((kind, _)) =
            ways.iter().find(|(kind, own)| own[0].kinds.iter().any(|one| one.name() == *kind))
        {
            bail!("the first `{kind}` has one in itself");
        }
        let mut table = Table { ways, rows, first: Vec::new(), kept: 0 };
        for at in 0..table.rows.len() {
            table.first.push(table.kept);
            table.kept += table.lines_of(&table.rows[at]);
        }
        Ok(table)
    }

    /// How many lines go through the ways of all operands: of each kind all of them, and the first ones together once.
    pub fn kept(&self) -> usize {
        self.kept
    }

    fn lines_of(&self, row: &Row) -> usize {
        1 + row.kinds.iter().map(|kind| self.others(kind)).sum::<usize>()
    }

    /// How many ways there are besides the first one.
    fn others(&self, kind: &Kind) -> usize {
        match kind {
            Kind::One(name) => self.ways[name].len() - 1,
            Kind::Again(_) => 0,
        }
    }

    /// The line with this number.
    pub fn line(&self, at: usize, random: &mut Random) -> String {
        if at >= self.kept {
            let row = usize::try_from(random.below(self.rows.len() as u64)).unwrap_or(0);
            return self.write(&self.rows[row], &mut |_, ways| {
                usize::try_from(random.below(ways as u64)).unwrap_or(0)
            });
        }
        let row = self.first.partition_point(|first| *first <= at) - 1;
        // Which operand takes which way; the first line has none that does not take its first one.
        let mut left = at - self.first[row];
        let mut turn = None;
        for (operand, kind) in self.rows[row].kinds.iter().enumerate() {
            let others = self.others(kind);
            if left == 0 || turn.is_some() {
                break;
            }
            if left <= others {
                turn = Some((operand, left));
            }
            left = left.saturating_sub(others);
        }
        self.write(&self.rows[row], &mut |operand, _| match turn {
            Some((own, way)) if Some(own) == operand => way,
            _ => 0,
        })
    }

    /// A row with a way for each of its operands. `choose` has the place of the operand in the row, none for one inside of another, and how many ways there are.
    fn write(&self, row: &Row, choose: &mut dyn FnMut(Option<usize>, usize) -> usize) -> String {
        let mut text = row.texts[0].clone();
        let mut before: BTreeMap<&String, String> = BTreeMap::new();
        for (operand, kind) in row.kinds.iter().enumerate() {
            if let Kind::One(name) = kind {
                let ways = &self.ways[name];
                let way = &ways[choose(Some(operand), ways.len())];
                before.insert(name, self.write(way, &mut |_, ways| choose(None, ways)));
            }
            text += &before[kind.name()];
            text += &row.texts[operand + 1];
        }
        text
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;
    use std::path::Path;

    use super::*;

    /// The functions that no row calls, by how their paths begin or end, each with the reason.
    const WITHOUT: [(&str, &str); 10] = [
        ("Temporal.Now", "another time each time"),
        ("toLocale", "`locales.js` has the texts of a locale"),
        ("Math.random", "another number each time"),
        ("Date.now", "another time each time"),
        ("AsyncFromSyncIterator", "no program gets one: `for await` and `yield*` call it"),
        ("ForInIterator", "no program gets one: `for` with `in` calls it"),
        ("Function.prototype.", "`caller` and `arguments` of a function are in `tests/profiles/`"),
        ("RegExp.multiline", "only SpiderMonkey has it, as `$*`"),
        ("InternalError", "only SpiderMonkey has it: `tests/profiles/internal-error.js`"),
        ("AbstractModuleSource", "the host has it, and no engine gives it"),
    ];
    /// Others that are no property, or that are the same function under another name.
    const OTHERS: [&str; 6] = [
        "ErrorCaptureStackTraceGetter",
        "ErrorCaptureStackTraceSetter",
        "Function.prototype",
        "ThrowTypeError",
        "RegExp.$'",
        "RegExp.$*",
    ];

    /// The functions that the rows call by their paths, with `on` and `make`.
    fn paths(table: &Table) -> BTreeSet<String> {
        let call = |text: &str, word: &str| -> Vec<String> {
            let is_it = |at: &usize| !text[..*at].ends_with(|c: char| c.is_alphanumeric());
            let all = text.match_indices(word).map(|(at, _)| at).filter(is_it);
            all.filter_map(|at| Some(text[at + word.len()..].split_once('\'')?.0.to_string())).collect()
        };
        let texts = table.rows.iter().map(|row| row.texts.concat());
        texts.flat_map(|text| [call(&text, "on('"), call(&text, "make('")].concat()).collect()
    }

    /// The paths of all built-in functions that the transcribed texts have steps for: `%get Map.prototype.size%` and `%Iterator.prototype [ Symbol.iterator ]%` as a row calls them.
    fn built_in() -> BTreeSet<String> {
        const MARK: &str = "id := n%\"%";
        let (mut found, mut todo) =
            (BTreeSet::new(), vec![Path::new("../../lean/Ecma/Gen/Es2026").to_path_buf()]);
        while let Some(directory) = todo.pop() {
            for entry in std::fs::read_dir(&directory).unwrap() {
                let path = entry.unwrap().path();
                if path.is_dir() {
                    todo.push(path);
                    continue;
                }
                let text = std::fs::read_to_string(&path).unwrap();
                let names =
                    text.match_indices(MARK).filter_map(|(at, _)| text[at + MARK.len()..].split_once("%\""));
                found.extend(names.map(|(name, _)| {
                    let name = name
                        .replace(" [ Symbol.", ".@")
                        .replace(" ]", "")
                        .replace("IteratorPrototype", "Iterator.prototype");
                    let name = name.replace("GeneratorPrototype", "Generator.prototype");
                    name.replace("IteratorHelperPrototype", "IteratorHelper.prototype")
                }));
            }
        }
        found
    }

    /// spec 004 FR6: every built-in function of the transcribed texts has a row, or stands among those that have none with the reason; and what has a row is one.
    #[test]
    fn every_function_has_a_row() {
        let table = Table::load().unwrap();
        let (all, rows) = (built_in(), paths(&table));
        assert!(all.len() > 800, "only {} functions are found", all.len());
        let is_without = |path: &&String| {
            let own = path.trim_start_matches("get ").trim_start_matches("set ");
            OTHERS.contains(&own)
                || WITHOUT.iter().any(|(word, _)| {
                    own.starts_with(word) && *word != "Function.prototype."
                        || own.contains(&format!(".{word}"))
                        || *word == "Function.prototype."
                            && ["caller", "arguments"].iter().any(|last| own == format!("{word}{last}"))
                })
        };
        let missing: Vec<&String> =
            all.iter().filter(|path| !rows.contains(*path) && !is_without(path)).collect();
        assert!(missing.is_empty(), "no row calls {missing:?}");
        let unknown: Vec<&String> = rows.difference(&all).collect();
        assert!(unknown.is_empty(), "no text has {unknown:?}");
    }

    const SMALL: &str = "# A small one.\nnumber 1\nnumber 2\nnumber f($other)\nother 'a'\nother 'b'\n\non {get M,N}.{p,q}: $number, $other\nnew N: {A,B}\nline [on('M.r', `${1}`), { a: 1, b: '$1' }, $number]\nmaybe\nmaybe !\nline $number$maybe = $=number\n";

    /// spec 004 FR6: a path and an operand stand for each of the things in their braces, and an object and the dollars of a text for themselves.
    #[test]
    fn rows_stand_for_functions() {
        let table = Table::read(SMALL).unwrap();
        let all: Vec<String> = paths(&table).into_iter().collect();
        assert_eq!(all, ["M.r", "N", "N.p", "N.q", "get M.p", "get M.q"]);
        let line = |at| table.line(at, &mut Random(1));
        assert_eq!(table.kept(), 4 * 4 + 2 + 3 + 4);
        assert_eq!(
            [line(0), line(1), line(2), line(3)],
            [
                "on('get M.p', 1, 'a')",
                "on('get M.p', 2, 'a')",
                "on('get M.p', f('a'), 'a')",
                "on('get M.p', 1, 'b')",
            ]
        );
        assert_eq!([line(16), line(17)], ["make('N', A)", "make('N', B)"]);
        assert_eq!(line(18), "[on('M.r', `${1}`), { a: 1, b: '$1' }, 1]");
        assert_eq!([line(21), line(22), line(24)], ["1 = 1", "2 = 2", "1! = 1"]);
        let others: BTreeSet<String> = (0..500).map(|seed| table.line(25, &mut Random(seed))).collect();
        assert!(others.contains("on('N.q', f('b'), 'b')"), "{others:?}");
    }

    /// spec 004 FR6: a kind that nothing writes is found, and one that never ends.
    #[test]
    fn a_table_is_whole() {
        assert!(Table::read("on N: $number\n").is_err());
        assert!(Table::read("number 1\non N: $=number, $number\n").is_err());
        assert!(Table::read("number f($number)\non N: $number\n").is_err());
        let table = Table::load().unwrap();
        let all: BTreeSet<String> = (0..table.kept()).map(|at| table.line(at, &mut Random(1))).collect();
        assert!(all.len() + 200 > table.kept(), "{} lines of {} are different", all.len(), table.kept());
        assert!(all.iter().all(|line| !line.contains('\n') && line.len() < 1000));
    }
}
