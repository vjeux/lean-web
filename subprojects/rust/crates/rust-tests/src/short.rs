//! Examples in a shorter form than that of `examples.txt`, for whoever writes many at once: `rust-tests add <text> <file>` puts those of a file behind the examples that a text has.
//!
//! ```text
//! # A line that stands in front of all that is new.
//! macro.proc.derive.output/2
//! + !m #[derive(m::Nothing)] struct S;
//! -macro.proc.derive.output,items.syntax !m #[derive(m::Writes1)] struct S;
//! items.mod.outlined.intro/1
//! + mod a; fn f(x: a::S) {} @@ a.rs @@ pub struct S;
//! - @2015 mod b;
//! ```
//!
//! A sentence stands by its name, and under it its programs: `+` is taken, and `-` is refused by one of the rules behind it, or by that of the sentence where none stands there. In front of a program can be
//! its edition, `@2015`, the type of its crate, `!bin` or `!proc-macro`, and the crates of `tests/macros` that it's given, `!with=m` or `!m` for that one. Behind it are the files that lie beside it, and `\n`
//! is a line feed.

use std::fmt::Write as _;
use std::path::Path;

use anyhow::{Context as _, Result, bail, ensure};
use conformance::examples::{Example, Examples, Of};
use serde_json::{Value, json};

/// A program of the short form, as the example that it stands for.
fn example(sentence: &str, line: &str) -> Result<Example> {
    let (is_taken, rest) = match line.split_at_checked(1) {
        Some(("+", rest)) => (true, rest),
        Some(("-", rest)) => (false, rest),
        _ => bail!("`{line}`: a program is taken, `+`, or refused, `-`"),
    };
    let (rules, mut rest) =
        rest.split_once(' ').with_context(|| format!("`{line}`: a program stands behind a space"))?;
    let (mut edition, mut kind, mut with) = ("2024", None, None);
    while let Some((word, more)) = rest.split_once(' ') {
        match word.split_at_checked(1) {
            Some(("@", year)) if word != "@@" => edition = year,
            Some(("!", "m")) => with = Some("m"),
            Some(("!", own)) => match own.strip_prefix("with=") {
                Some(name) => with = Some(name),
                None => kind = Some(own),
            },
            _ => break,
        }
        rest = more;
    }
    let mut texts = rest.split(" @@ ").map(|text| text.replace("\\n", "\n"));
    let program = texts.next().unwrap_or_default();
    let files: Vec<String> = texts.collect();
    ensure!(files.len().is_multiple_of(2), "`{line}`: a file beside the program has a name and a text");
    // The fields stand in this order in the file.
    let mut written = format!("{{\"edition\":{},\"check\":{}", json!(edition), json!(program));
    if let Some(name) = with {
        let _ = write!(written, ",\"with\":{}", json!([name]));
    }
    if let Some(kind) = kind {
        let _ = write!(written, ",\"crate type\":{}", json!(kind));
    }
    if !files.is_empty() {
        let all: Vec<String> =
            files.chunks(2).map(|own| format!("{}:{}", json!(own[0]), json!(own[1]))).collect();
        let _ = write!(written, ",\"files\":{{{}}}", all.join(","));
    }
    written.push('}');
    let own = sentence.rsplit_once('/').map_or(sentence, |(rule, _)| rule);
    let rules: Vec<&str> = if rules.is_empty() { vec![own] } else { rules.split(',').collect() };
    let answer = match (is_taken, &rules[..]) {
        (true, _) => json!({ "verdict": "ok" }),
        (false, [rule]) => json!({ "error": rule }),
        (false, rules) => json!({ "error": rules }),
    };
    let input: Value = serde_json::from_str(&written)?;
    Ok(Example { written, input, answers: vec![("text".to_string(), answer)] })
}

/// The examples of a text with those of a file behind them, and how many there are for how many sentences.
pub fn added(before: &str, given: &str) -> Result<(String, usize, usize)> {
    let mut all = Examples::read(before)?;
    let (mut comments, mut sentence) = (vec![String::new()], None::<usize>);
    let (mut count, mut sentences) = (0, 0);
    for line in given.lines().filter(|line| !line.trim().is_empty()) {
        if line.starts_with('#') {
            comments.push(line.to_string());
        } else if line.starts_with(['+', '-']) {
            let at = sentence.with_context(|| format!("`{line}`: a program stands under its sentence"))?;
            let (_, name, of) = &mut all.sentences[at];
            let Of::Examples(own) = of else { bail!("{name} can have no examples, says the file") };
            let one = example(name, line)?;
            ensure!(own.iter().all(|other| other.input != one.input), "{name}: `{line}` is there already");
            own.push(one);
            count += 1;
        } else {
            sentences += 1;
            let at = all.sentences.iter().position(|(_, name, _)| name == line).unwrap_or_else(|| {
                all.sentences.push((
                    std::mem::replace(&mut comments, vec![String::new()]),
                    line.to_string(),
                    Of::Examples(Vec::new()),
                ));
                all.sentences.len() - 1
            });
            sentence = Some(at);
        }
    }
    let wrong = all.wrong();
    ensure!(wrong.is_empty(), "{}", wrong.join("\n"));
    Ok((all.write(), count, sentences))
}

/// Put the examples of a file into those of a text.
pub fn add(data: &Path, text: &str, file: &Path) -> Result<()> {
    let found = conformance::examples::of_part(data)?;
    let (_, path, _) =
        found.iter().find(|(name, ..)| name == text).with_context(|| format!("no text is called {text}"))?;
    let given = std::fs::read_to_string(file).with_context(|| format!("reading {}", file.display()))?;
    let (written, count, sentences) = added(&std::fs::read_to_string(path)?, &given)?;
    std::fs::write(path, written)?;
    println!("{}: {count} examples for {sentences} sentences", path.display());
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn short_examples_become_long_ones() {
        let given = "a.b/1\n+ fn f() {}\n- @2015 !m \"\\n\" @@ a.rs @@ x\n-c.d,e.f !bin g\n";
        let (written, count, sentences) = added("", given).unwrap();
        assert_eq!((count, sentences), (3, 1));
        assert_eq!(
            written,
            "\na.b/1\n  {\"edition\":\"2024\",\"check\":\"fn f() {}\"}\n    text {\"verdict\":\"ok\"}\n  {\"edition\":\"2015\",\"check\":\"\\\"\\n\\\"\",\"with\":[\"m\"],\"files\":{\"a.rs\":\"x\"}}\n    text {\"error\":\"a.b\"}\n  {\"edition\":\"2024\",\"check\":\"g\",\"crate type\":\"bin\"}\n    text {\"error\":[\"c.d\",\"e.f\"]}\n"
        );
    }

    #[test]
    fn what_is_wrong_is_refused() {
        for given in ["+ fn f() {}\n", "a.b/1\n+ x\n", "a.b/1\n+ x\n+ x\n- y\n", "a.b/1\n+ x\n- y @@ a.rs\n"]
        {
            assert!(added("", given).is_err(), "{given}");
        }
    }
}
