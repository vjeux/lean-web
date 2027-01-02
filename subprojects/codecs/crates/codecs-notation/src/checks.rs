//! What the text asks of a stream, as steps in its own functions: `checks.txt` says of each paragraph where it can be asked and how. A decoder does
//! not run them (spec 068 FR6); `Codecs.Av1.check` does, and says by its paragraph what does not hold.

use std::collections::{BTreeMap, BTreeSet};
use std::iter::Peekable;

use anyhow::{Context as _, Result, bail, ensure};

use crate::marks::units;
use crate::parse;
use crate::read::Read;
use crate::readings::{built_in, steps};
use crate::scopes::Routine;
use crate::signs::{Form, Piece};
use crate::tree::{Expr, Function, Item, Stmt};

/// Where in a function.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Where {
    First,
    /// At its end, and before every `return`.
    Last,
    /// Behind everything that gives this name a value.
    Behind(String),
    /// Behind the place where this element is read, and not where its value is inferred.
    Read(String),
}

#[derive(Clone, Debug)]
struct Check {
    section: String,
    places: Vec<String>,
    function: String,
    at: Where,
    steps: Vec<Stmt>,
    /// The line that says it, for messages.
    line: usize,
}

#[derive(Debug, Default)]
pub struct Checks {
    /// As they are written.
    lines: Vec<String>,
    all: Vec<Check>,
    /// The variables that only the checks have, with their first values.
    given: Vec<(String, i64)>,
    /// The functions that only the checks call, with the place that says what they mean.
    functions: Vec<(String, Vec<String>, Function, usize)>,
    /// Those whose steps the text has itself: its places, which of its pieces, the name, and the line.
    taken: Vec<(String, Vec<String>, usize, String, usize)>,
}

impl Checks {
    pub fn parse(source: &str) -> Result<Checks> {
        let mut own = Checks { lines: source.lines().map(str::to_string).collect(), ..Checks::default() };
        let mut lines = source.lines().enumerate().peekable();
        while let Some((at, line)) = lines.next() {
            let words: Vec<&str> = line.split_whitespace().collect();
            let what = || format!("checks.txt, line {}: `{line}`", at + 1);
            match words[..] {
                [] => {}
                [first, ..] if first.starts_with('#') => {}
                ["given", name, value] => own.given.push((name.into(), value.parse().with_context(what)?)),
                ["defines", section, paragraph] => {
                    let code = below(&mut lines);
                    let places = units(paragraph).with_context(what)?;
                    for item in
                        parse::items(&Piece::cut(&code, Form::Code, at + 2)?.signs).with_context(what)?
                    {
                        let Item::Function(mut function) = item else { bail!("{}: no function", what()) };
                        function.body = function.body.into_iter().map(built_in).collect();
                        own.functions.push((section.to_string(), places.clone(), function, at + 1));
                    }
                }
                ["takes", section, paragraph, piece, name] => {
                    let places = units(paragraph).with_context(what)?;
                    let piece = piece.parse().with_context(what)?;
                    own.taken.push((section.into(), places, piece, name.into(), at + 1));
                }
                ["check" | "note", section, all, function, ref place @ ..] => {
                    let code = below(&mut lines);
                    let place = match place {
                        ["first"] => Where::First,
                        ["last"] => Where::Last,
                        ["behind", name] => Where::Behind(name.to_string()),
                        ["read", name] => Where::Read(name.to_string()),
                        _ => bail!("{}: no place", what()),
                    };
                    let steps = steps(&code, at + 2).with_context(what)?;
                    ensure!(!steps.is_empty(), "{}: nothing is asked", what());
                    own.all.push(Check {
                        section: section.into(),
                        places: units(all).with_context(what)?,
                        function: function.into(),
                        at: place,
                        steps,
                        line: at + 1,
                    });
                }
                _ => bail!("{}: no check", what()),
            }
        }
        Ok(own)
    }

    /// Make the functions whose steps the text has itself.
    pub fn take(&mut self, pieces: &[Read]) -> Result<()> {
        for (section, places, piece, name, line) in std::mem::take(&mut self.taken) {
            let own = pieces.iter().find(|own| own.section == section && own.piece == piece);
            let own = own.with_context(|| format!("{section} has no piece {piece}"))?;
            let step = |item: &Item| match item {
                Item::Step(step) => Ok(step.clone()),
                _ => bail!("{section}: piece {piece} has more than steps"),
            };
            let body = own.items.iter().map(step).collect::<Result<_>>()?;
            self.functions.push((section, places, Function { name, parameters: vec![], body }, line));
        }
        Ok(())
    }

    pub fn given(&self) -> &[(String, i64)] {
        &self.given
    }

    /// The places that have one: `6.8.2/38`, `B.3/note-1`.
    pub fn places(&self) -> BTreeSet<String> {
        let checks = self.all.iter().map(|own| (&own.section, &own.places));
        let functions = self.functions.iter().map(|(section, places, ..)| (section, places));
        let all = checks.chain(functions);
        all.flat_map(|(section, places)| places.iter().map(move |own| format!("{section}/{own}"))).collect()
    }

    /// The functions of the text in which each place is asked.
    pub fn asked_in(&self) -> BTreeMap<String, BTreeSet<String>> {
        let mut all: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for own in &self.all {
            for place in &own.places {
                all.entry(format!("{}/{place}", own.section)).or_default().insert(own.function.clone());
            }
        }
        all
    }

    /// What the marks of a text, `7.4.3/148 Codecs.H264.Checked.slice_data`, say of a place that is asked and do not say where: each with the functions in which it is.
    pub fn misplaced(&self, marks: &str) -> Vec<String> {
        let functions = self.asked_in();
        let mut all = Vec::new();
        for line in marks.lines().filter(|line| line.contains("Codecs.")) {
            let Some((place, names)) = line.split_once(' ') else { continue };
            let Some(own) = functions.get(place) else { continue };
            let is_it = |name: &str| {
                name.rsplit_once(".Checked.").is_some_and(|(_, function)| own.contains(function))
            };
            if !names.split(", ").any(is_it) {
                all.push(format!(
                    "{line}: it is asked in {}",
                    own.iter().cloned().collect::<Vec<_>>().join(", ")
                ));
            }
        }
        all
    }

    /// The places of each check with its lines, as they are written, and for steps that the text has itself what they are with its slips corrected.
    pub fn said(&self) -> Vec<(Vec<String>, String)> {
        let below = |line: usize| {
            let own = self.lines[line..].iter().take_while(|own| own.starts_with(' '));
            std::iter::once(&self.lines[line - 1])
                .chain(own)
                .map(|own| format!("{own}\n"))
                .collect::<String>()
        };
        let of =
            |section: &str, places: &[String]| places.iter().map(|own| format!("{section}/{own}")).collect();
        let checks = self.all.iter().map(|own| (of(&own.section, &own.places), below(own.line)));
        let mut seen = BTreeSet::new();
        let functions = self.functions.iter().filter(|own| seen.insert(own.3));
        let functions = functions.map(|(section, places, own, line)| {
            let mut said = below(*line);
            if said.starts_with("takes") {
                let mut signs = Vec::new();
                own.body.iter().for_each(|step| step.signs(&mut signs));
                said.push_str(&format!("  {}\n", signs.join(" ")));
            }
            (of(section, places), said)
        });
        checks.chain(functions).collect()
    }

    pub fn functions(&self) -> impl Iterator<Item = (&str, &Function)> {
        self.functions.iter().map(|(section, _, own, _)| (&**section, own))
    }

    /// Put each check into its function. Gives the names of the functions that have some.
    pub fn put(&self, routines: &mut [Routine]) -> Result<BTreeSet<String>> {
        let places: BTreeMap<String, usize> =
            routines.iter().enumerate().map(|(at, own)| (own.function.name.clone(), at)).collect();
        let mut changed = BTreeSet::new();
        // Several at one place stand in their order: those behind something and at the beginning are put there from the last one on, and those at an end from the first.
        let (ends, others): (Vec<&Check>, Vec<&Check>) =
            self.all.iter().partition(|own| own.at == Where::Last);
        for own in others.into_iter().rev().chain(ends) {
            let at = places.get(&own.function);
            let at =
                at.with_context(|| format!("checks.txt, line {}: there is no {}", own.line, own.function))?;
            let routine = &mut routines[*at];
            let said = Stmt::Said(format!("{}/{}", own.section, own.places.join(",")), own.steps.clone());
            let body = &mut routine.function.body;
            let count = match &own.at {
                Where::First => {
                    body.insert(0, said);
                    1
                }
                Where::Last => {
                    let count = put(body, &said, &|step| matches!(step, Stmt::Return(_)), true);
                    if !matches!(body.last(), Some(Stmt::Return(_))) {
                        body.push(said);
                    }
                    count + 1
                }
                Where::Behind(name) => put(body, &said, &|step| gives(step, name), false),
                Where::Read(name) => {
                    let is_read = |step: &Stmt| matches!(step, Stmt::Read(to, _) if to.base() == Some(name));
                    put(body, &said, &is_read, false)
                }
            };
            ensure!(count > 0, "checks.txt, line {}: {} has no such place", own.line, own.function);
            // They are no part of what the text has there.
            routine.first = 0;
            changed.insert(own.function.clone());
        }
        Ok(changed)
    }
}

/// The lines below one, which are indented.
fn below<'a>(lines: &mut Peekable<impl Iterator<Item = (usize, &'a str)>>) -> String {
    let mut code = String::new();
    while let Some((_, line)) = lines.next_if(|(_, line)| line.starts_with(' ')) {
        code.push_str(line);
        code.push('\n');
    }
    code
}

/// Whether a statement gives a variable or an element with this name a value: `a` is any place of it, and `a[1][i]` that place alone, as it is written.
pub fn gives(step: &Stmt, name: &str) -> bool {
    let is_it = |to: &Expr| match name.contains('[') {
        true => crate::scopes::written(to).replace(' ', "") == name,
        false => to.base() == Some(name),
    };
    match step {
        Stmt::Set(to, ..) | Stmt::Read(to, _) | Stmt::Copy(to, _) => is_it(to),
        Stmt::Invoke(_, _, outputs) => outputs.iter().any(|own| is_it(&own.to)),
        _ => false,
    }
}

/// Put a statement before or behind each one that is meant. Gives how many there were.
pub fn put(all: &mut Vec<Stmt>, said: &Stmt, is_it: &dyn Fn(&Stmt) -> bool, before: bool) -> usize {
    let mut count = 0;
    let mut at = 0;
    while at < all.len() {
        if is_it(&all[at]) {
            all.insert(if before { at } else { at + 1 }, said.clone());
            count += 1;
            at += 2;
        } else {
            count += inside(&mut all[at], said, is_it, before);
            at += 1;
        }
    }
    count
}

fn inside(step: &mut Stmt, said: &Stmt, is_it: &dyn Fn(&Stmt) -> bool, before: bool) -> usize {
    // A statement alone, where only one stands, becomes a block with it.
    let one = |own: &mut Box<Stmt>| {
        if is_it(own) {
            let step = std::mem::replace(&mut **own, Stmt::Break);
            **own = Stmt::Block(if before { vec![said.clone(), step] } else { vec![step, said.clone()] });
            1
        } else {
            inside(own, said, is_it, before)
        }
    };
    match step {
        Stmt::If(_, yes, no) => one(yes) + no.as_mut().map_or(0, one),
        Stmt::While(_, body) | Stmt::DoWhile(body, _) | Stmt::For(_, _, _, body) => one(body),
        Stmt::Block(all) => put(all, said, is_it, before),
        // What another check does is no place for this one.
        _ => 0,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::scopes::Kind;

    fn routine(source: &str) -> Routine {
        let own = parse::items(&Piece::cut(source, Form::Code, 1).unwrap().signs).unwrap();
        let [Item::Function(function)] = &own[..] else { panic!("one function") };
        let function = function.clone();
        Routine {
            section: "9".into(),
            first: 0,
            function,
            outputs: vec![],
            own: BTreeSet::new(),
            kind: Kind::Code,
        }
    }

    fn signs(own: &Routine) -> String {
        let mut signs = Vec::new();
        own.function.body.iter().for_each(|step| step.signs(&mut signs));
        signs.join(" ")
    }

    /// spec 068 FR21: a check stands at the beginning of a function, at each of its ends, or behind whatever gives a name its value, also where one statement stands alone.
    #[test]
    fn checks_stand_in_their_places() {
        let source = "f( n ) {\n  a = n\n  if ( n )\n    a = 2\n  if ( a )\n    return 1\n  b = a\n}\n";
        let put = |own: &str| {
            let mut all = [routine(source)];
            Checks::parse(own).unwrap().put(&mut all).map(|_| signs(&all[0]))
        };
        let count = |own: &str| signs(&routine(source)).matches(own).count();
        assert_eq!((count("a ="), count("return")), (2, 1));
        assert!(put("check 1 1 f first\n  c = 1\n").unwrap().starts_with("said 1/1 { c = 1 } a = n"));
        assert_eq!(put("check 1 1 f behind a\n  c = 1\n").unwrap().matches("c = 1").count(), 2);
        // One place of an array is not another one of it.
        let lists = "f( n ) {\n  a[ 0 ][ n ] = 1\n  a[ 1 ][ n ] = 2\n}\n";
        let mut all = [routine(lists)];
        Checks::parse("check 1 1 f behind a[1][n]\n  c = 1\n").unwrap().put(&mut all).unwrap();
        assert!(signs(&all[0]).ends_with("a [ 1 ] [ n ] = 2 said 1/1 { c = 1 }"), "{}", signs(&all[0]));
        let last = put("check 1 1 f last\n  c = 1\ncheck 1 2 f last\n  c = 2\n").unwrap();
        assert_eq!(last.matches("said 1/1 { c = 1 } said 1/2 { c = 2 }").count(), 2, "{last}");
        assert!(
            put("check 1 1 f behind d\n  c = 1\n").is_err() && put("check 1 1 g first\n  c = 1\n").is_err()
        );
        assert!(Checks::parse("check 1 1 f first\n").is_err() && Checks::parse("asks 1 1\n").is_err());
    }

    /// spec 068 FR21, spec 004 FR25: a check has the paragraphs that it is for, with its lines as somebody reads them.
    #[test]
    fn checks_are_tied_to_their_paragraphs() {
        let own = Checks::parse(crate::spec::AV1.checks).unwrap();
        let all = own.said();
        let of = |unit: &str| all.iter().filter(|(places, _)| places.iter().any(|own| own == unit)).count();
        assert!(of("6.2.2/2") == 1 && of("6.2.2/3") == 0);
        assert!(all.iter().all(|(places, said)| !places.is_empty() && said.lines().count() > 1));
        assert!(own.places().contains("6.2.2/2"));
    }
}
