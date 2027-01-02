//! The commands of OpenGL ES 3.0, each as its section declares it, with the several that `{1234}` and `{if}` stand for (§2.3).

use std::fmt::Write as _;

use anyhow::{Context as _, Result, bail, ensure};

use crate::page::Page;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Command {
    pub section: String,
    pub returns: String,
    pub name: String,
    pub parameters: Vec<(String, String)>,
}

/// What a declaration begins with.
const RETURNS: [&str; 7] = ["void", "boolean", "enum", "uint", "int", "sync", "ubyte"];

/// The sections whose declarations are only examples of the notation.
const EXAMPLES: [&str; 1] = ["2.3"];

/// The type that a letter in a name stands for (table 2.1).
fn type_of(descriptor: &str) -> Option<&'static str> {
    Some(match descriptor {
        "i" => "int",
        "i64" => "int64",
        "f" => "float",
        "ui" => "uint",
        _ => return None,
    })
}

pub fn read(page: &Page) -> Result<Vec<Command>> {
    let mut out: Vec<Command> = Vec::new();
    for (section, lines) in page.all() {
        if EXAMPLES.contains(&section) {
            continue;
        }
        let lines: Vec<String> = lines.iter().map(|line| line.text()).collect();
        for one in declarations(&lines) {
            for command in several(section, &one).with_context(|| format!("{section}: `{one}`"))? {
                match out.iter().find(|own| own.name == command.name) {
                    None => out.push(command),
                    Some(own) => ensure!(
                        own.parameters.len() == command.parameters.len(),
                        "{} is declared in {} and {section}, each time otherwise",
                        own.name,
                        own.section
                    ),
                }
            }
        }
    }
    ensure!(!out.is_empty(), "no commands");
    Ok(out)
}

/// What a line of a declaration can go on with.
const TYPES: [&str; 17] = [
    "const", "enum", "int", "uint", "int64", "uint64", "sizei", "intptr", "sizeiptr", "float", "boolean",
    "bitfield", "void", "char", "sync", "T", "*params",
];

/// Every `void Name( … );` in the lines of a section. What stands in the middle of one and is no parameter is a table, which the page has there.
fn declarations(lines: &[String]) -> Vec<String> {
    let mut out = Vec::new();
    let mut open = String::new();
    for line in lines {
        let first = line.split_whitespace().next().unwrap_or_default();
        if open.is_empty() {
            let begins = line.split_once(' ').is_some_and(|(returns, rest)| {
                let name = rest.trim_start_matches('*').split('(').next().unwrap_or_default();
                let is_name = name.starts_with(|c: char| c.is_ascii_uppercase());
                RETURNS.contains(&returns) && is_name && rest.contains('(') && !name.contains([';', '.', ','])
            });
            if begins {
                open = line.clone();
            }
        } else if TYPES.contains(&first) || line.ends_with(");") {
            open.push(' ');
            open.push_str(line);
        }
        if open.ends_with(");") {
            out.push(std::mem::take(&mut open));
        }
    }
    out
}

/// The commands that one declaration stands for.
fn several(section: &str, text: &str) -> Result<Vec<Command>> {
    let (head, parameters) = text.split_once('(').context("no parameters")?;
    let (returns, name) = head.split_once(' ').context("no name")?;
    let returns = if name.starts_with('*') { format!("{returns}*") } else { returns.to_string() };
    let parameters = parameters.trim_end_matches(");").trim();
    // Each name with the type that `T` has in it.
    let mut names: Vec<(String, Option<&str>)> = vec![(String::new(), None)];
    let mut rest = name.trim_start_matches('*').trim();
    while let Some((before, behind)) = rest.split_once('{') {
        let (inside, behind) = behind.split_once('}').context("a brace without its end")?;
        let inside = inside.trim();
        // `1234` and `if` are several, and `ui` is one.
        let words = inside.split([',', ' ']).filter(|word| !word.is_empty());
        let choices: Vec<String> = words
            .flat_map(|word| {
                let is_several = word.chars().all(|c| c.is_ascii_digit() || "if".contains(c));
                if is_several { word.chars().map(String::from).collect() } else { vec![word.to_string()] }
            })
            .collect();
        names = names
            .iter()
            .flat_map(|(start, own)| {
                choices
                    .iter()
                    .map(move |choice| (format!("{start}{before}{choice}"), type_of(choice).or(*own)))
            })
            .collect();
        rest = behind;
    }
    let named = |(start, own): (String, Option<&str>)| {
        let name = format!("{start}{rest}").replace(' ', "_");
        // `Uniform{1234}ui` says its type without braces.
        let own = own.or_else(|| type_of(name.trim_end_matches('v').trim_start_matches(|c| c != 'u')));
        let parameters = parameters.split(',').map(str::trim).filter(|one| !one.is_empty() && *one != "void");
        let parameters = parameters
            .map(|one| {
                let (type_, name) = one.rsplit_once(' ').with_context(|| format!("`{one}` has no name"))?;
                let pointers = name.len() - name.trim_start_matches('*').len();
                let type_ = type_
                    .split(' ')
                    .map(|word| if word == "T" { own.unwrap_or(word) } else { word })
                    .collect::<Vec<_>>()
                    .join(" ");
                Ok((format!("{type_}{}", "*".repeat(pointers)), name.trim_start_matches('*').to_string()))
            })
            .collect::<Result<Vec<_>>>()?;
        Ok(Command { section: section.to_string(), returns: returns.clone(), name, parameters })
    };
    names.into_iter().map(named).collect()
}

/// The type of a datum, and how it is given: a pointer to what is only read has `const` in front of it, and a list has its `v` alone behind the name of the command.
fn type_and_passing(type_: &str, is_list: bool, is_question: bool) -> Result<(&'static str, &'static str)> {
    let is_const = type_.starts_with("const ");
    let name = type_.trim_start_matches("const ").trim_end_matches('*').trim_end_matches(" * const").trim();
    let own = match name {
        "enum" => "enumerant",
        "int" => "integer",
        "uint" => "unsigned",
        "int64" => "long",
        "uint64" => "unsignedLong",
        "sizei" => "size",
        "sizeiptr" => "longSize",
        "intptr" => "offset",
        "float" => "number",
        "boolean" => "truth",
        "bitfield" => "flags",
        "sync" => "sync",
        "char" | "ubyte" => "character",
        "void" if type_ == "void" => "nothing",
        "void" => "memory",
        other => bail!("`{other}` is no type of the text"),
    };
    let passing = if is_const {
        "read"
    } else if type_.ends_with('*') || (is_list && is_question) {
        "written"
    } else {
        "itself"
    };
    Ok((own, passing))
}

/// The commands as Lean.
pub fn list(all: &[Command]) -> Result<String> {
    let mut out =
        String::from("\n/-- The commands, each from its section. -/\ndef commands : List Prototype := [\n");
    for (i, one) in all.iter().enumerate() {
        let count = one.parameters.len();
        let parameters = one.parameters.iter().enumerate().map(|(k, (type_, name))| {
            let is_list = k + 1 == count && one.name.ends_with('v');
            let (type_, passing) = type_and_passing(type_, is_list, one.name.starts_with("Get"))?;
            Ok(format!("⟨{name:?}, .{type_}, .{passing}⟩"))
        });
        let parameters = parameters.collect::<Result<Vec<_>>>()?.join(", ");
        let (returns, _) = type_and_passing(&one.returns, false, false)?;
        let end = if i + 1 < all.len() { "," } else { "" };
        let _ = writeln!(out, "    ⟨{:?}, {:?}, .{returns}, [{parameters}]⟩{end}", one.section, one.name);
    }
    out.push_str("  ]\n");
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn all(lines: &[&str]) -> Vec<String> {
        let lines: Vec<String> = lines.iter().map(|line| line.to_string()).collect();
        let found =
            declarations(&lines).iter().flat_map(|one| several("2", one).unwrap()).collect::<Vec<_>>();
        let parameters = |own: &Command| {
            own.parameters
                .iter()
                .map(|(type_, name)| format!("{type_} {name}"))
                .collect::<Vec<_>>()
                .join(", ")
        };
        found.iter().map(|own| format!("{} {}({})", own.returns, own.name, parameters(own))).collect()
    }

    /// spec 067 FR9: a declaration stands for a command with each number and each type in its braces, goes over lines and around a table, and has its pointers in its types.
    #[test]
    fn commands_stand_for_several() {
        let found = all(&["sets it with", "void Set{12}{if ui}v( int at, const", "T *values );", "and then"]);
        assert_eq!(found.len(), 6);
        assert_eq!(found[0], "void Set1iv(int at, const int* values)");
        assert_eq!(found[1], "void Set1fv(int at, const float* values)");
        assert_eq!(found[5], "void Set2uiv(int at, const uint* values)");
        let around = all(&["void Put( enum target,", "Name Type Value", "FIRST int 1", "sizei width );"]);
        assert_eq!(around, ["void Put(enum target, sizei width)"]);
        assert_eq!(all(&["boolean IsOne( uint name );"]), ["boolean IsOne(uint name)"]);
        assert_eq!(all(&["enum Ask( void );", "void is no command (at all);"]), ["enum Ask()"]);
    }
}
