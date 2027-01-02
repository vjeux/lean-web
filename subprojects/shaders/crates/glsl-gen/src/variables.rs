//! The variables and constants of chapter 7, which the text has as declarations.

use anyhow::{Context as _, Result, bail, ensure};

use crate::page::{Line, Page};

/// A variable that is there without a declaration, or a member of the one structure that is.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Variable {
    pub section: String,
    /// `in`, `out`, `const`, `uniform`, `attribute`, `varying`, or nothing of a special variable of GLSL ES 1.00, or the name of the structure that it is a member of.
    pub storage: String,
    pub precision: Option<String>,
    pub type_: String,
    pub name: String,
    /// How many elements it has, as the text says it: a number, or the name of a constant.
    pub count: Option<String>,
    pub value: Option<i64>,
}

pub fn read(page: &Page) -> Result<Vec<Variable>> {
    let mut found = Vec::new();
    for (section, lines) in page.under("7") {
        found.extend(of(section, lines)?);
    }
    ensure!(!found.is_empty(), "no variables");
    Ok(found)
}

const PRECISIONS: [&str; 3] = ["lowp", "mediump", "highp"];
const STORAGES: [&str; 6] = ["in", "out", "const", "uniform", "attribute", "varying"];

fn of(section: &str, lines: &[Line]) -> Result<Vec<Variable>> {
    let text: String = lines
        .iter()
        .filter(|line| line.is_fixed)
        .map(|line| line.text().split("//").next().unwrap_or_default().to_string() + " ")
        .collect();
    let mut out = Vec::new();
    let mut inside: Option<String> = None;
    for part in text.split_inclusive([';', '{', '}']) {
        let (own, end) = part.split_at(part.len() - 1);
        let words: Vec<&str> = own.split_whitespace().collect();
        match (end, &words[..]) {
            ("{", ["struct", name]) => inside = Some(name.to_string()),
            ("}", []) => {}
            // The one behind the structure.
            (";", []) if inside.is_some() => inside = None,
            (";", words) => out.push(variable(section, inside.as_deref(), words)?),
            _ if part.trim().is_empty() => {}
            _ => bail!("{section}: `{part}` is no declaration"),
        }
    }
    ensure!(inside.is_none(), "{section}: a structure has no end");
    Ok(out)
}

fn variable(section: &str, inside: Option<&str>, words: &[&str]) -> Result<Variable> {
    let shown = words.join(" ");
    let (declared, value) = match shown.split_once('=') {
        Some((declared, value)) => (
            declared,
            Some(value.trim().parse().with_context(|| format!("{section}: the value of `{shown}`"))?),
        ),
        None => (shown.as_str(), None),
    };
    let mut words: Vec<&str> = declared.split_whitespace().collect();
    let mut take =
        |all: &[&str]| words.first().is_some_and(|word| all.contains(word)).then(|| words.remove(0));
    let storage = take(&STORAGES);
    let precision = take(&PRECISIONS);
    let [type_, name] = words[..] else { bail!("{section}: `{shown}` is no declaration") };
    let (name, count) = match name.split_once('[') {
        Some((name, count)) => (name, Some(count.trim_end_matches(']').to_string())),
        None => (name, None),
    };
    ensure!(inside.is_none() || storage.is_none(), "{section}: `{shown}` is no member");
    Ok(Variable {
        section: section.to_string(),
        storage: inside.or(storage).unwrap_or_default().to_string(),
        precision: precision.map(str::to_string),
        type_: type_.to_string(),
        name: name.to_string(),
        count,
        value,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::page::Cell;

    fn lines(all: &[&str]) -> Vec<Line> {
        let line = |text: &&str| Line {
            page: 1,
            cells: vec![Cell { left: 130.0, right: 230.0, text: text.to_string() }],
            is_bold: false,
            is_italic: false,
            is_fixed: true,
        };
        all.iter().map(line).collect()
    }

    /// spec 067 FR4: a declaration is read with its storage, its precision, its elements and its value, and the members of a structure by its name.
    #[test]
    fn declarations_of_glsl_are_read() {
        let all = lines(&[
            "//",
            "const mediump int gl_MaxThings = -8;",
            "mediump vec4 gl_Data[gl_MaxThings];",
            "struct gl_Range {",
            "highp float near; // n",
            "};",
            "uniform gl_Range gl_DepthRange;",
        ]);
        let found = of("7.4", &all).unwrap();
        let shown: Vec<String> = found
            .iter()
            .map(|one| {
                format!(
                    "{} {} {} {:?} {:?}",
                    one.storage,
                    one.type_,
                    one.name,
                    one.count.as_deref(),
                    one.value
                )
            })
            .collect();
        assert_eq!(
            shown,
            [
                "const int gl_MaxThings None Some(-8)",
                " vec4 gl_Data Some(\"gl_MaxThings\") None",
                "gl_Range float near None None",
                "uniform gl_Range gl_DepthRange None None"
            ]
        );
        for wrong in ["int;", "in out highp float x y;", "const int a = b;", "struct A { in int x; };"] {
            assert!(of("7.1", &lines(&[wrong])).is_err(), "{wrong}");
        }
    }
}
