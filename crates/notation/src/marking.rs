//! `notation units`, `mark` and `read`: the units of ECMA-262 with their marks (`units::marks`), for whoever writes or reads them.

use anyhow::{Context, Result, ensure};
use notation::library::in_parallel;
use units::marks::{Once, Signed, marks};

use crate::clauses::{Before, Units, general_of, lines_of, name_of_sentence, with_marks, with_reference};
use crate::coverage::{Unit, own_units};
use crate::edition::{Edition, Transcribed, parts};
use crate::known::Known;
use crate::layout::Words;
use crate::texts::marks_of;

/// Whether a unit is named, or what it is in: its clause, or the table that it is a cell of. A clause has two names, its id and its `number`;
/// with a `*` behind the number, `9.5*`, the clauses inside it are meant as well.
fn is_named(unit: &str, number: Option<&str>, name: &str) -> bool {
    let is_inside = |all: &str, start: &str, end: char| {
        all.strip_prefix(start).is_some_and(|rest| rest.is_empty() || rest.starts_with(end))
    };
    is_inside(unit, name, '/')
        || number.is_some_and(|number| match name.strip_suffix('*') {
            Some(start) => is_inside(number, start, '.'),
            None => number == name,
        })
}

/// What to print beside the units.
pub struct Asked {
    /// The Lean that the mark of a unit names, under it.
    pub lean: bool,
    /// Only the units whose mark a second agent has still to read.
    pub unread: bool,
}

/// Print units of the texts of an input: those that are named, those of the clauses that are named, or all that wait for something. A line has the unit,
/// its kind, what it waits for or why it is left out, its mark, and what it says.
pub fn print(texts: &[Units], names: &[&str], asked: &Asked) -> Result<()> {
    let mut out = String::new();
    let mut once = Once::default();
    let mut found = vec![false; names.len()];
    let editions: Vec<Edition> = texts.iter().map(|units| units.read.edition.clone()).collect();
    let mut all = Vec::new();
    for units in texts {
        let own = own_units(units.all()?, &units.read.edition, &editions)?;
        all.extend(own.into_iter().map(|unit| (units, unit)));
    }
    for (units, unit) in all {
        let number = units.library.known.number_of(&unit.unit);
        let mut is_asked = false;
        for (name, found) in names.iter().zip(&mut found) {
            if is_named(&unit.unit, number, name) {
                (is_asked, *found) = (true, true);
            }
        }
        if !is_asked && (!names.is_empty() || unit.waits.is_empty() || unit.excluded.is_some())
            || asked.unread && !(unit.mark.is_some() && unit.is_unread())
        {
            continue;
        }
        let state = unit.excluded.map_or_else(
            || unit.waits.iter().cloned().collect::<Vec<_>>().join("; "),
            |why| format!("({why})"),
        );
        let mark = unit.mark.as_deref().unwrap_or("-");
        out += &format!("{}\t{}\t{state}\t{mark}\t{}\n", unit.unit, unit.kind, unit.says.replace('\n', " "));
        if asked.lean
            && let Some(mark) = &unit.mark
        {
            let said = units.library.known.lean_of(&marks(mark)?).join("\n");
            once.show(&said).lines().for_each(|line| out += &format!("    {line}\n"));
        }
    }
    print!("{out}");
    let nothing: Vec<&str> =
        names.iter().zip(found).filter(|(_, found)| !found).map(|(name, _)| *name).collect();
    ensure!(nothing.is_empty(), "no unit is called or is in {}", nothing.join(", "));
    Ok(())
}

/// Whether every mark of these texts names what there is, and every reading is of a sentence that there is; and what there is to say of each. They are read beside each other, and what is said of them stands in their order.
pub fn check(project: &Known, texts: &[Edition]) -> Result<(bool, String)> {
    let before = Before::default();
    let (mut ok, mut all) = (true, String::new());
    for one in in_parallel(texts, |text| check_one(&Units::with(project, text, &before)?)) {
        let (is_right, says) = one?;
        all += &says;
        ok &= is_right;
    }
    Ok((ok, all))
}

fn check_one(units: &Units) -> Result<(bool, String)> {
    let all = units.all()?;
    let mut says = String::new();
    let there = all.iter().map(|unit| unit.unit.clone());
    let sentences = units.read.book.sentences.iter().map(|(_, words)| name_of_sentence(words));
    let gone = units.library.readings.gone(&there.chain(sentences).collect());
    if !gone.is_empty() {
        says += &format!("readings.txt has what is not there any more: {}\n", gone.join(", "));
    }
    let marked = all.iter().filter(|unit| unit.mark.is_some()).count();
    let open = all.iter().filter(|unit| unit.mark.is_some() && unit.is_unread()).count();
    let name = &units.read.edition.name;
    says += &format!("{name}: {marked} sentences have a mark, {open} of them wait for a second reader\n");
    Ok((gone.is_empty(), says))
}

/// Write marks into the layouts, or into `marks.txt` of a text that has none, from lines `<unit> <mark>`.
pub fn mark(units: &Units, lines: &str) -> Result<()> {
    let edition = &units.read.edition;
    let spec = edition.text()?;
    let mut wanted = marks_of(lines)?;
    for (unit, mark) in &wanted {
        let clause = unit.split('/').next().unwrap_or_default();
        units.library.known.check(&marks(mark)?, clause).with_context(|| format!("the mark of {unit}"))?;
    }
    let count = wanted.len();
    let texts = lines_of(&spec);
    if !edition.is_committed() {
        let all = marks_of(&edition.marks()?)?.into_iter().chain(wanted.clone()).collect();
        for part in &units.read.transcribed {
            with_marks(&texts, &part.layout, &mut wanted)?;
        }
        ensure!(wanted.is_empty(), "no such units: {}", wanted.into_keys().collect::<Vec<_>>().join(", "));
        edition.write_marks(&all)?;
        println!("{count} marks");
        return Ok(());
    }
    for part in parts(&spec) {
        let known = units.read.transcribed.iter().find(|known| known.id == part.id).cloned();
        let mut of_part = known.unwrap_or_else(|| Transcribed {
            id: part.id.clone(),
            top: part.top.clone(),
            clauses: vec![],
            layout: part.text(&spec).iter().map(|(_, line)| format!("{line}\n")).collect(),
            words: Words::default(),
        });
        let before = wanted.len();
        of_part.layout = with_marks(&texts, &of_part.layout, &mut wanted)?;
        if wanted.len() < before {
            edition.write(&part, &of_part)?;
        }
    }
    ensure!(wanted.is_empty(), "no such units: {}", wanted.into_keys().collect::<Vec<_>>().join(", "));
    println!("{count} marks");
    Ok(())
}

/// Say that a lane has read the marks of some units, or of all units of some clauses. They count as read until the words, the mark or the
/// Lean change. A unit that has its mark from the phrasebook stands for all that do.
pub fn read(units: &mut Units, lane: &str, names: &[&str]) -> Result<()> {
    let all = units.all()?;
    let (book, library) = (&units.read.book, &mut units.library);
    let signed = Signed::of(names)?;
    ensure!(!signed.names.is_empty(), "which units: `read --by <lane> <clause number or id, or unit> …`");
    let marked = || all.iter().filter_map(|unit| Some((unit, unit.mark.as_deref()?)));
    let is_it = |unit: &str, name: &str| is_named(unit, library.known.number_of(unit), name);
    for name in &signed.names {
        ensure!(marked().any(|(unit, _)| is_it(&unit.unit, name)), "no unit with a mark is called `{name}`");
    }
    let is_asked = |unit: &Unit| signed.names.iter().any(|name| is_it(&unit.unit, name));
    let mut waiting = Vec::new();
    for (unit, mark) in marked().filter(|(unit, _)| unit.is_unread() && is_asked(unit)) {
        let marks = marks(mark)?;
        let general = general_of(book, &unit.says).filter(|(of, _)| with_reference(of, &unit.says) == mark);
        let reading = match general {
            Some((of, words)) => (name_of_sentence(words), library.known.number(words, of, &marks)),
            None => (unit.unit.clone(), library.known.number(&unit.says, mark, &marks)),
        };
        waiting.push((unit.unit.clone(), reading));
    }
    let (readings, left) = signed.of_waiting(&waiting, is_it)?;
    library.readings.sign(readings, lane);
    library.readings.write(&units.read.edition.data)?;
    println!("{} read, and {left} are left as they were", waiting.len() - left);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::is_named;

    /// spec 010 FR12: a clause is named by its id or its number, and with a `*` everything inside it is meant.
    #[test]
    fn units_are_named_by_numbers_too() {
        let is = |name| is_named("sec-jobs/prose-2", Some("9.5"), name);
        for name in ["sec-jobs", "sec-jobs/prose-2", "9.5", "9.5*", "9*"] {
            assert!(is(name), "{name}");
        }
        for name in
            ["sec-job", "sec-jobs/prose", "sec-jobs/prose-1", "9", "9.", "9.5.1", "9.5.1*", "9.*", "*"]
        {
            assert!(!is(name), "{name}");
        }
        assert!(!is_named("sec-hosts/prose-1", Some("9.50"), "9.5*"));
        assert!(
            is_named("sec-hosts/prose-1", None, "sec-hosts") && !is_named("sec-hosts/prose-1", None, "9*")
        );
    }
}
