//! `pdf-tests shown <program> <examples> [all]`: the pages of a file of examples beside each other, as the text has them, as the viewers show them and as our program does with each profile.
//! Where ours isn't what it has to be, a line says so; without `all` only these are printed. `pdf-tests shown <program> <examples> count` holds the standards profile to the text's answers alone: how many sentences and
//! inputs of each section come out otherwise, and then which, with both answers.

use std::collections::{BTreeMap, BTreeSet};
use std::process::ExitCode;
use std::time::Duration;

use anyhow::{Result, bail};
use conformance::examples::{Examples, TEXT, is_same};
use conformance::{Limits, Outcome, Program, Worker};
use serde_json::{Value, json};

use crate::examples::{PROFILES, line_of, own_of, question, right};

pub fn main(arguments: &[String]) -> ExitCode {
    match run(arguments) {
        Ok(()) => ExitCode::SUCCESS,
        Err(why) => {
            eprintln!("{why:#}");
            ExitCode::from(2)
        }
    }
}

/// Whether an answer is the text's. `|` stands where an edge goes through the middle of a square, and either color is right there. A file that the text refuses has to be refused for a fault in it, and not for something that isn't built.
fn is_the_texts(text: &Value, own: &Value) -> bool {
    let why = line_of(own);
    if text.get("error").is_some() {
        return own.get("error").is_some() && !why.contains("unsupported") && !why.contains("limit");
    }
    let said = line_of(text);
    own.get("error").is_none()
        && said.chars().count() == why.chars().count()
        && said.chars().zip(why.chars()).all(|(one, other)| one == '|' || one == other)
}

/// How many sentences and inputs of each section the standards profile answers otherwise than the text.
fn count(ours: &mut Worker, read: &Examples) -> Result<()> {
    let mut sections: BTreeMap<String, [BTreeSet<String>; 2]> = BTreeMap::new();
    let mut inputs: BTreeMap<String, [usize; 2]> = BTreeMap::new();
    let mut wrong = Vec::new();
    for (name, example) in read.all() {
        let Some((_, text)) = example.answers.iter().find(|(who, _)| who == TEXT) else { continue };
        let own = match ours.ask(&question(&example.request()?, PROFILES[0])?)? {
            Outcome::Answer(answer) => own_of(&answer),
            other => json!({ "error": format!("{other:?}") }),
        };
        let sentence = name.rsplit_once('/').map_or(name.as_str(), |(own, _)| own).to_string();
        let section = sentence.split('/').next().unwrap_or_default().to_string();
        let (of, number) = (sections.entry(section.clone()).or_default(), inputs.entry(section).or_default());
        of[0].insert(sentence.clone());
        number[0] += 1;
        if !is_the_texts(text, &own) {
            of[1].insert(sentence);
            number[1] += 1;
            wrong.push(format!(
                "{name} {}\n    text {}\n    ours {}",
                example.written,
                line_of(text),
                line_of(&own)
            ));
        }
    }
    let sum = |i: usize| {
        (
            sections.values().map(|own| own[i].len()).sum::<usize>(),
            inputs.values().map(|own| own[i]).sum::<usize>(),
        )
    };
    for (section, [all, others]) in &sections {
        println!(
            "{section}: {} of {} sentences otherwise, {} of {} inputs",
            others.len(),
            all.len(),
            inputs[section][1],
            inputs[section][0]
        );
    }
    let (all, others) = (sum(0), sum(1));
    println!("all: {} of {} sentences otherwise, {} of {} inputs\n", others.0, all.0, others.1, all.1);
    wrong.iter().for_each(|own| println!("{own}"));
    Ok(())
}

fn run(arguments: &[String]) -> Result<()> {
    let [program, file, more @ ..] = arguments else {
        bail!("`shown` takes our program and a file of examples")
    };
    let limits = Limits { steps: 0, time: Duration::from_secs(60), memory: 4_096 };
    let mut ours = Worker::new(Program { path: program.into(), args: Vec::new() }, limits);
    let read = Examples::read(&std::fs::read_to_string(file)?)?;
    if more.iter().any(|own| own == "count") {
        return count(&mut ours, &read);
    }
    let (mut asked, mut others) = (0, 0);
    for (name, example) in read.all() {
        let request = example.request()?;

        let mut all: Vec<(String, Value)> = example.answers.clone();
        let mut wrong = Vec::new();
        for profile in PROFILES {
            let own = match ours.ask(&question(&request, profile)?)? {
                Outcome::Answer(answer) => own_of(&answer),
                other => json!({ "error": format!("{other:?}") }),
            };
            if right(example, profile).is_ok_and(|right| !is_same(right, &own)) {
                wrong.push(profile);
            }
            all.push((format!("ours {profile}"), own));
        }
        asked += 1;
        let viewers: Vec<&Value> =
            example.answers.iter().filter(|(who, _)| who != TEXT).map(|(_, own)| own).collect();
        let differ = viewers.windows(2).any(|two| !is_same(two[0], two[1]));
        others += usize::from(!wrong.is_empty());
        if more.is_empty() && wrong.is_empty() && !differ {
            continue;
        }
        println!("{name} {}", example.written);
        if !wrong.is_empty() {
            println!("  other than it has to be: {}", wrong.join(", "));
        }
        if differ {
            println!("  the viewers differ");
        }
        let rows = |own: &Value| -> Vec<String> {
            if let Some(text) = own.get("text") {
                return vec![text.to_string()];
            }
            own["page"].as_array().map_or_else(
                || vec![own["error"].to_string().chars().take(70).collect()],
                |rows| rows.iter().filter_map(|row| row.as_str().map(str::to_string)).collect(),
            )
        };
        // Who says the same stands together.
        let mut kinds: Vec<(Vec<String>, Vec<String>)> = Vec::new();
        for (who, own) in &all {
            let own = rows(own);
            match kinds.iter_mut().find(|(_, rows)| *rows == own) {
                Some((names, _)) => names.push(who.clone()),
                None => kinds.push((vec![who.clone()], own)),
            }
        }
        for (names, rows) in kinds {
            println!("    {}: {}", names.join(", "), rows.join("/"));
        }
    }
    println!("{asked} examples, {others} of them other than they have to be");
    Ok(())
}
