//! Lists of cases (`<dl class=switch>`) as steps that the reader knows.
//!
//! “Switch on _x_: ↪ *"a"* … ↪ Otherwise …” says the same as “If _x_ is *"a"*: … Otherwise: …”, and becomes that. The step in front keeps
//! its place and its number, and has the mark [`GOES_ON`] at its end: what it says about the cases is in the cases, and it goes on with
//! them. “If _p_ is null, then switch on _x_:” has only “If _p_ is null:” left to say ([`left`]), and “Switch on _x_:” nothing.
//!
//! “Let _x_ be …:” with a value for each case has “Let _x_ be” in each. “… a new request, initialized as follows:” (CSP §5.5) with a value for each
//! item becomes one line, `…, with { method → *"POST"* ⁏ client → null }`, and with steps for each item a step for each.

use crate::prose::Text;
use crate::whatwg::Step;

/// What a step ends with that goes on with the cases under it.
pub const GOES_ON: &str = "↪";

/// In front of each case, and of each further one that shares its steps.
const CASE: &str = "↪ ";

/// What a list of cases makes of the step in front of it.
pub struct Placed {
    /// The step in front.
    pub line: Text,
    /// The steps under it.
    pub under: Vec<Step>,
}

/// The words in front of what a list of cases is about, as they stand in HTML §4.8.14.2, WebVTT §6.4, Encrypted Media §3.2.2.2, Referrer Policy
/// §8.3 and others.
const SUBJECTS: &[&str] = &[
    "follow the steps for the value of ",
    "follow the steps for ",
    "execute the statements corresponding to the value of ",
    "jump to the entry that matches the value of ",
    "corresponding to the value of ",
    "corresponding to the state of ",
    "in the following list corresponding to ",
    "is determined by ",
    "determined by the value of ",
    "switch on the value of ",
    "switch on ",
    "switching on ",
    "depending on the value of ",
    "depending on ",
    "dependent on ",
    "based on the value of ",
    "based on ",
    "defined by the ",
];

/// Where what a list of cases is about ends.
const ENDS: &[&str] = &[
    " and run ",
    " and execute ",
    " and return ",
    ", and execute ",
    ", and run ",
    ", run ",
    ", if it happens ",
    " from the following list",
    " as follows",
];

/// Sentences that only say that one of the cases counts, in small letters and without what stands at their end: those of HTML (§4.8.4.3, §4.8.7,
/// §4.8.11, §4.10.20, §4.12.5, §6.6.4, §6.11, §8.5.6), WebDriver BiDi (§7.2.2, §7.3.3.2), Indexed Database (§7.1), Web Animations (§4.4),
/// Encrypted Media (§3.2.2.2), WebDriver, CSS Typed OM and others.
const CHOICES: &[&str] = &[
    "look at the first code point",
    "run the steps under the first matching condition",
    "run the appropriate steps from the following list",
    "run the appropriate step from the following list",
    "run the appropriate set of steps from the following list",
    "run the appropriate set of substeps from the following list",
    "jump to the appropriate step below",
    "jump to the appropriate set of steps from the following list",
    "in the following list of conditions and associated steps, run the first set of steps for which the associated condition is true",
    "perform the steps corresponding to the first matching condition from the following",
    "perform the steps corresponding to the first matching condition from below",
    "perform the steps corresponding to the first matching condition below",
    "perform the steps according to the first matching condition below",
    "follow the steps for the first matching condition from the following list",
    "use the first matching item from this list",
    "run the first matching set of steps from the following list",
    "jump to the first appropriate step",
    "apply the first applicable set of substeps from the following list",
    "jump to the first applicable entry from the following list",
    "handle the content as given by the first of the following cases that matches",
];

/// What stands in front of “depending on _x_” and says nothing more, in HTML §2.1.1, DOM §4.4 and §6.1, CSS Typed OM §5.8 and others.
const DO: &[&str] = &[
    "do the following",
    "run the following steps",
    "run these steps",
    "perform the following steps",
    "perform the appropriate set of steps below",
    "execute the first matching statement",
    "return the first matching statement",
];

/// What says that each case is a condition of its own, and the first that is true counts: in HTML §3.1.7, DOM §4.4, WebDriver BiDi §7.2.2, Web
/// Animations and others.
const FIRST_TRUE: &[&str] = &[
    "first matching condition",
    "first matching statement",
    "for which the associated condition is true",
    "first condition that ",
    "first of these conditions that ",
];

/// The step of CSS Syntax §4.3.1 whose cases are about what it has consumed.
pub const CONSUMES: &str = "Consume the next input code point.";

/// What can be the last case.
fn is_otherwise(case: &str) -> bool {
    // The star of the last is a note's.
    let others = [
        "Otherwise",
        "Anything else",
        "anything else",
        "Any other value",
        "Any other case",
        "Everything else",
        "An unsupported value*",
    ];
    others.contains(&case) || case.starts_with("Otherwise (")
}

/// The parts of `↪ a ↪ b`, each without a colon or a comma of its own.
fn parts(case: &Text) -> Vec<Text> {
    let mut out = Vec::new();
    let mut rest = case.strip_prefix(CASE).map_or_else(|| case.clone(), |rest| case.piece(rest));
    loop {
        let end = rest.find(" ↪ ");
        let one = rest.slice(0, end.unwrap_or(rest.len()));
        let words = one.trim_end_matches([':', ',', ' ']);
        out.push(one.slice(0, words.len()));
        match end {
            Some(at) => rest = rest.slice(at + " ↪ ".len(), rest.len()),
            None => return out,
        }
    }
}

/// The condition that a case says itself: “If _x_ is null”, “Otherwise, if _x_ is null”.
fn condition(part: &Text) -> Option<Text> {
    let starts = ["If ", "Otherwise, if ", "Otherwise if ", "Else, if ", "Else if "];
    let rest = starts.iter().find_map(|start| part.strip_prefix(start))?;
    // “If _x_ is a text sequence, then:”
    Some(part.piece(rest.strip_suffix(", then").unwrap_or(rest)))
}

/// Whether some words are a condition: “_x_ is null”, and not “A start tag whose tag name is *"p"*”.
fn is_condition(part: &str) -> bool {
    let verbs = [
        " is ",
        " are ",
        " has ",
        " have ",
        " does ",
        " contains ",
        " equals ",
        " matches ",
        " was ",
        " were ",
        " exists",
        " starts with ",
        " implements ",
    ];
    let things = ["A ", "An ", "Any ", "For ", "When ", "One "];
    verbs.iter().any(|verb| part.contains(verb)) && !things.iter().any(|thing| part.starts_with(thing))
}

/// What a step with a list of cases says about them.
#[derive(Default)]
struct Lead {
    /// What it says besides: sentences in front, or a condition that the cases are under.
    left: Option<Text>,
    /// What the cases are about.
    subject: Option<Text>,
    /// How the subject and a case belong together, when it is not “is”.
    relation: Option<&'static str>,
    /// What each case that is only a value does with it: “Let _x_ be”, “Set _t_ to”, “Return”.
    takes: Option<Text>,
    /// Whether everything else that it says is in the cases.
    is_whole: bool,
}

/// The sentences of a text, by where a full stop has a capital letter or a parenthesis behind it.
fn sentences(text: &Text) -> Vec<Text> {
    let mut out = Vec::new();
    let mut from = 0;
    loop {
        let end = end_of_sentence(text, from);
        if end == text.len() {
            out.push(text.slice(from, end));
            return out;
        }
        out.push(text.slice(from, end - 1));
        from = end;
    }
}

/// Where the sentence after the one at a place begins, or the end of the text: “e.g. ” ends none.
pub fn end_of_sentence(text: &str, from: usize) -> usize {
    let is_end = |at: &usize| {
        text[at + 2..].starts_with(|c: char| c.is_ascii_uppercase() || c == '(' || c == '_')
            && !text[..*at].ends_with("e.g")
            && !text[..*at].ends_with("i.e")
    };
    let mut ends = text[from..].match_indices(". ").map(|(at, _)| from + at).filter(is_end);
    ends.next().map_or(text.len(), |at| at + 2)
}

/// What stands in front of an instruction, when that is nothing or a line for other steps: “If _p_ is null, then ”, “For each _x_ of _xs_, ”.
fn before_instruction(before: &Text) -> Option<Option<Text>> {
    let trimmed = |words: &str| {
        let words = words.trim_end_matches([',', ' ']);
        words.strip_suffix(" then").unwrap_or(words).trim_end_matches([',', ' ']).len()
    };
    let mut end = trimmed(before);
    let small = before[..end].to_lowercase();
    let small = small.strip_suffix(", if any").unwrap_or(&small);
    if let Some(words) = DO.iter().find(|words| small.ends_with(**words)) {
        end = trimmed(&before[..small.len() - words.len()]);
    }
    let words = &before[..end];
    let is_line =
        ["If ", "Otherwise, if ", "For each ", "While "].iter().any(|start| words.starts_with(start));
    match (words.is_empty(), is_line) {
        (true, _) => Some(None),
        (_, true) => Some(Some(Text::of(&[&before.slice(0, end), &":"]))),
        _ => None,
    }
}

/// Whether a value says a verb: “↪ is present”.
fn has_verb(value: &str) -> bool {
    ["is ", "are ", "does ", "has "].iter().any(|verb| value.starts_with(verb))
}

/// What a step in front of a list of cases says about `values`, their words. The last sentence that says something counts.
fn lead(intro: &Text, values: &[Text]) -> Lead {
    let sentences = sentences(intro);
    let mut about = None;
    for (i, sentence) in sentences.iter().enumerate().rev() {
        let Some(found) = lead_of(sentence, values) else { continue };
        if !found.is_whole {
            about = about.or(Some(found));
            continue;
        }
        // The other sentences stay.
        let mut left: Vec<Text> = sentences[..i].to_vec();
        left.extend(found.left);
        left.extend_from_slice(&sentences[i + 1..]);
        let left = (!left.is_empty()).then(|| Text::join(&left, " "));
        return Lead { left, ..found };
    }
    Lead { left: Some(intro.clone()), ..about.unwrap_or_default() }
}

/// What one sentence in front of a list of cases says about them, if it says anything.
fn lead_of(whole: &Text, values: &[Text]) -> Option<Lead> {
    let words = whole.trim_end_matches([':', '.', ',', ' ']);
    let sentence = whole.slice(0, words.len());
    let small = sentence.to_lowercase();
    if sentence.is_empty() {
        return Some(Lead { is_whole: true, ..Lead::default() });
    }
    // “Run the appropriate steps from the following list:” (HTML §4.8.11.5)
    let choice = small.strip_suffix(", if any").or(small.strip_suffix(", if one applies")).unwrap_or(&small);
    if let Some(words) = CHOICES.iter().find(|words| choice.ends_with(**words))
        && let Some(left) = before_instruction(&sentence.slice(0, choice.len() - words.len()))
    {
        return Some(Lead { left, is_whole: true, ..Lead::default() });
    }
    if runs_a_cell(whole) {
        return Some(Lead { is_whole: true, ..Lead::default() });
    }
    // “Switch on _x_ and run the associated steps:”, “Let _x_ be determined by switching on _y_:”
    let found = SUBJECTS.iter().find_map(|start| Some((small.find(start)?, start.len())));
    let mut subject = None;
    if let Some((at, len)) = found {
        let rest = &sentence[at + len..];
        let end = ENDS.iter().filter_map(|end| rest.find(end)).min().unwrap_or(rest.len());
        subject = Some(sentence.slice(at + len, at + len + end));
        if let Some(left) = before_instruction(&sentence.slice(0, at)) {
            return Some(Lead { left, subject, is_whole: true, ..Lead::default() });
        }
    }
    // “run the steps associated with the first ASCII case-insensitive match for _x_:”
    const MATCH: &str = "the first ascii case-insensitive match for ";
    if let Some(at) = small.find(MATCH) {
        let subject = Some(sentence.slice(at + MATCH.len(), sentence.len()));
        return Some(Lead {
            subject,
            relation: Some(" is an ASCII case-insensitive match for "),
            ..Lead::default()
        });
    }
    // “If _x_ is:”, “If _x_.`c` is an instance of:”, “If _x_ …” with the cases “is null” and “is not null”.
    let (line, rest) = match sentence.strip_prefix("Otherwise, if ") {
        Some(rest) => (Some("Otherwise:"), rest),
        None => (None, sentence.strip_prefix("If ").unwrap_or_default()),
    };
    let is_plain =
        !rest.contains(", ") || rest.starts_with('(') && rest.trim_end_matches(" is").ends_with(')');
    if !rest.is_empty() && is_plain && values.iter().all(|value| condition(value).is_none()) {
        let ends = [" is an instance of", " is a", " is an", " is", " are", HAS_VERBS];
        let end = ends.iter().find_map(|end| rest.strip_suffix(end));
        if let Some(rest) = end.or_else(|| have_verbs(values).then_some(rest)) {
            // “If _p_ is null and _x_ is:”
            let (condition, about) =
                rest.rsplit_once(" and ").map_or((None, rest), |(condition, about)| (Some(condition), about));
            let left = match condition {
                Some(condition) => Some(Text::of(&[
                    &sentence.slice(0, sentence.len() - whole_rest(&sentence, condition)),
                    &":",
                ])),
                None => line.map(Text::from),
            };
            return Some(Lead {
                left,
                subject: Some(sentence.piece(about)),
                is_whole: true,
                ..Lead::default()
            });
        }
    }
    // “Process _x_ as follows:”: the cases say what about it.
    let is_process = sentence.starts_with("Process ")
        && ["as follows", "according to the appropriate case below"]
            .iter()
            .any(|end| sentence.ends_with(end));
    if is_process && values.iter().all(|value| condition(value).is_some() || is_otherwise(value)) {
        return Some(Lead { is_whole: true, ..Lead::default() });
    }
    let takes = takes(&sentence);
    (takes.is_some() || subject.is_some()).then(|| Lead {
        subject,
        is_whole: takes.is_some(),
        takes,
        ..Lead::default()
    })
}

/// How much of a sentence follows one of its parts.
fn whole_rest(sentence: &str, part: &str) -> usize {
    sentence.as_ptr() as usize + sentence.len() - (part.as_ptr() as usize + part.len())
}

/// What stands for the verbs of the cases behind “If _x_”.
const HAS_VERBS: &str = " …";

/// Whether the cases go on with “If _x_” by verbs of their own.
fn have_verbs(values: &[Text]) -> bool {
    values.iter().any(|value| has_verb(value))
        && values.iter().all(|value| has_verb(value) || is_otherwise(value))
}

/// “Let _x_ be”, “Let _x_ and _y_ be”, “Set _t_ to”, “Return”, from a sentence that says the values case by case.
fn takes(sentence: &Text) -> Option<Text> {
    let is_alone = |rest: &str| {
        let rest = rest.trim_start_matches([',', ' ']);
        let ways = ["", "as follows", "the following", "the result of"];
        let says = [
            "determined ",
            "a value determined by ",
            "based on ",
            "depending on ",
            "dependent on ",
            "computed based on ",
            "defined by ",
            "corresponding to ",
            "the first matching statement",
            "the result corresponding to ",
            "the result of the first matching statement",
        ];
        ways.contains(&rest) || says.iter().any(|way| rest.starts_with(way))
    };
    if sentence.starts_with("Let _") {
        let end = sentence
            .find(" be")
            .filter(|at| !sentence[at + " be".len()..].starts_with(|c: char| c.is_alphabetic()))?
            + " be".len();
        let rest = &sentence[end..];
        // “Let _limit_ be a number based on …”: what it is comes in front of what it is based on.
        let is_kind = ["based on ", "depending on ", "determined by "].iter().any(|way| rest.contains(way))
            && !rest.contains(", ");
        return (is_alone(rest) || is_kind).then(|| sentence.slice(0, end));
    }
    if sentence.starts_with("Set ") {
        if sentence.ends_with(" to") {
            return Some(sentence.clone());
        }
        if let Some(end) = sentence.find(" to ").map(|at| at + " to".len()) {
            return is_alone(&sentence[end..]).then(|| sentence.slice(0, end));
        }
        let end = [" as follows", " based on ", " depending on "]
            .iter()
            .filter_map(|way| sentence.find(way))
            .min()?;
        return Some(Text::of(&[&sentence.slice(0, end), &" to"]));
    }
    // “_document_'s content type is determined by _namespace_:” (DOM §4.5.1)
    if let Some(end) = sentence
        .find(" is determined by ")
        .filter(|end| sentence.starts_with('_') && sentence[..*end].contains("'s "))
    {
        return Some(Text::of(&[&"Set ", &sentence.slice(0, end), &" to"]));
    }
    let rest = sentence.strip_prefix("Return")?;
    is_alone(rest).then(|| "Return".into())
}

/// What a step that goes on with its cases has to say itself: nothing, or some words. Of any other step: none.
pub fn left(text: &Text) -> Option<Option<Text>> {
    let intro = text.piece(text.strip_suffix(GOES_ON)?.trim_end());
    Some(match gives_items(&intro) {
        Some(start) => Some(Text::of(&[&start, &"."])),
        None => lead(&intro, &[]).left,
    })
}

/// The words of a value that is the whole of a step: “The value of _x_.”, “1 and 0xC0”. Behind other steps only one that says what it is of.
fn value(step: &Step, takes: &Text, is_only: bool) -> Option<Text> {
    let text = &step.text;
    if !step.body.is_empty() || text.ends_with(':') || sentences(text).len() > 1 {
        return None;
    }
    let words = text.strip_suffix('.').unwrap_or(text);
    // “_x_ is 100”, “The base is 16”: the value of what it is about.
    let name = takes.strip_prefix("Let _").and_then(|rest| rest.split('_').next()).unwrap_or_default();
    let spaced: String = name
        .chars()
        .flat_map(|c| if c.is_ascii_uppercase() { vec![' ', c.to_ascii_lowercase()] } else { vec![c] })
        .collect();
    let said = [format!("_{name}_ is "), format!("The {spaced} is ")];
    if let Some(rest) =
        said.iter().find_map(|start| words.strip_prefix(start.as_str())).filter(|_| !name.is_empty())
    {
        return Some(text.piece(rest));
    }
    if !is_only {
        return None;
    }
    let first = words.split([' ', ',']).next().unwrap_or_default();
    let is_thing = matches!(first, "The" | "A" | "An" | "True" | "False" | "Null" | "This's");
    let is_small =
        matches!(first, "the" | "a" | "an" | "null" | "true" | "false" | "undefined" | "this" | "this's");
    let is_marked = first.starts_with(|c: char| !c.is_ascii_alphabetic() && c != '↪' && c != '[');
    let asks = [" must ", " should ", " may ", " is ", " are "]
        .iter()
        .any(|verb| words.split(" if ").next().unwrap_or(words).contains(verb));
    if !(is_thing || is_small || is_marked) || asks {
        return None;
    }
    let words = text.slice(0, words.len());
    // A capital letter only starts the step.
    Some(if is_thing { words.small() } else { words })
}

/// The steps of a list of cases under the step in front of it.
pub fn placed(intro: &Text, cases: Vec<Step>, is_switch: bool) -> Placed {
    // Another list of items of the same thing.
    if let (Some(before), true) = (intro.strip_suffix(" }"), intro.contains(", with { "))
        && let Some(items) = items_on_a_line(&cases)
    {
        let more = items.piece(items.strip_prefix("{ ").unwrap_or_default());
        return Placed { line: Text::of(&[&intro.slice(0, before.len()), &" ⁏ ", &more]), under: vec![] };
    }
    let is_value = |case: &Step| {
        parts(&case.text)
            .iter()
            .all(|part| condition(part).is_none() && !is_otherwise(part) && !part.starts_with("For "))
    };
    if let Some(start) = gives_items(intro).filter(|_| cases.iter().all(is_value)) {
        let made = intro
            .strip_prefix("Let _")
            .and_then(|rest| rest.split_once('_'))
            .map(|(name, _)| format!("_{name}_"));
        return match (items_on_a_line(&cases), made) {
            (Some(items), _) => Placed { line: Text::of(&[&start, &", with ", &items]), under: vec![] },
            (None, Some(name)) => Placed { line: goes_on(intro), under: algorithms_of(&name, cases) },
            (None, None) => Placed { line: goes_on(intro), under: cases },
        };
    }
    let under = switch_or_list(intro, cases, is_switch);
    // “If the authenticator:” with the cases “is a U2F device” and others.
    let is_open = under.first().is_some_and(|case| {
        intro.trim_end_matches([':', ' ']) == case.text.split(" is ").next().unwrap_or_default()
    });
    let line = match is_open {
        true => Text::of(&[&intro.slice(0, intro.trim_end_matches([':', ' ']).len()), &HAS_VERBS, &":"]),
        false => intro.clone(),
    };
    Placed { line: goes_on(&line), under }
}

fn goes_on(intro: &Text) -> Text {
    Text::of(&[intro, &" ", &GOES_ON]).trimmed()
}

/// “Run the steps in the cell of the following table whose column header matches _x_ and whose row header matches _y_:”: what the columns and
/// what the rows are about.
fn cell_of(intro: &Text) -> Option<(Text, Text)> {
    let (_, rest) =
        intro.split_once("the steps in the cell of the following table whose column header matches ")?;
    let (column, row) = rest.split_once(" and whose row header matches ")?;
    let row = row.trim_end_matches([':', '.', ' ']);
    Some((intro.piece(column), intro.piece(row)))
}

/// Whether the step in front of a table says that one of its cells has the steps to run.
pub fn runs_a_cell(intro: &Text) -> bool {
    cell_of(intro).is_some()
}

/// The steps of a table whose cells have steps: a case for each row, and under it a case for each column.
pub fn cells(intro: &Text, mut rows: Vec<Vec<Step>>) -> Placed {
    let (column, row) = cell_of(intro).expect("the step says which cell counts");
    // “*"webgl"* or *"webgl2"*, if the user agent supports it”: both have to hold.
    let case = |i: usize, subject: &Text, header: &Text| {
        // A cell with a value has no full stop of its own.
        let header = &header.slice(0, header.trim_end_matches(['.', ' ']).len());
        let start = if i == 0 { "If " } else { "Otherwise, if " };
        match (is_otherwise(header), header.split_once(", if ")) {
            (true, _) => Text::of(&[&"Otherwise:", &header.nothing()]),
            (_, Some((value, condition))) => Text::of(&[
                &start,
                subject,
                &" is ",
                &header.piece(value),
                &", and ",
                &header.piece(condition),
                &":",
            ]),
            _ => Text::of(&[&start, subject, &" is ", header, &":"]),
        }
    };
    let columns = if rows.is_empty() { vec![] } else { rows.remove(0) };
    let mut under = Vec::new();
    for (i, cells) in rows.into_iter().enumerate() {
        let mut cells = cells.into_iter();
        let Some(header) = cells.next() else { continue };
        let of_columns = cells.zip(columns.iter().skip(1)).enumerate().map(|(k, (cell, header))| {
            let body = if cell.text.is_empty() { cell.body } else { vec![cell] };
            Step { label: None, text: case(k, &column, &header.text), body }
        });
        under.push(Step { label: None, text: case(i, &row, &header.text), body: of_columns.collect() });
    }
    Placed { line: goes_on(intro), under }
}

/// The cases of an algorithm that is only a list of them, by the paragraph in front.
pub fn switch(intro: &Text, cases: Vec<Step>) -> Vec<Step> {
    switch_or_list(intro, cases, true)
}

/// The cases as steps that say what they are about, where they or the step do: `↪ If c` is `If c:`, `Otherwise, if c:`; and under “Switch on
/// _x_:”, `↪ "a"` is `If _x_ is "a":`. A list of other things stays as it is.
fn switch_or_list(intro: &Text, cases: Vec<Step>, is_switch: bool) -> Vec<Step> {
    let all: Vec<Vec<Text>> = cases.iter().map(|case| parts(&case.text)).collect();
    let lead = lead(intro, &all.concat());
    let is_last = |parts: &[Text]| matches!(parts, [one] if is_otherwise(one));
    let every = |is: &dyn Fn(&Text) -> bool| {
        all.iter().filter(|parts| !is_last(parts)).all(|parts| parts.iter().all(is))
    };
    let conditions = every(&|part| condition(part).is_some());
    // “Switch on the interface _node_ implements:” (DOM §4.4)
    let interface =
        intro.split_once("on the interface ").and_then(|(_, rest)| rest.split_once(" implements"));
    if let Some((subject, _)) = interface.filter(|_| !conditions) {
        return one_of(&Text::of(&[&intro.piece(subject), &" "]), cases);
    }
    // HTML §13.2.5 and §13.2.6: what a state consumes, and the token that an insertion mode is given. The same of CSS Syntax §4.3 and §5.5.
    let given = [
        ("onsume the next input code point", "the current input code point"),
        ("Process _input_", "the next token"),
        ("Look at the first code point", "the first code point"),
        ("Consume the next input character:", "the current input character"),
        ("must handle the token as follows:", "the token"),
        ("depending on the first character", "the first character"),
    ];
    let given =
        given.iter().find(|(words, _)| intro.contains(words)).map(|(_, subject)| Text::from(*subject));
    let first_true = FIRST_TRUE.iter().any(|words| intro.contains(words));
    let subject =
        given.or_else(|| lead.subject.clone().filter(|_| !first_true || !every(&|part| is_condition(part))));
    let own =
        subject.is_none() && every(&|part| is_condition(part)) && (is_switch || first_true || lead.is_whole);
    if !conditions && !own && subject.is_none() {
        // What “Let _x_ be …:” makes can be one of several things that only a phrase of its own can tell.
        return if intro.starts_with("Let _") { one_of(&Text::default(), cases) } else { cases };
    }
    // Conditions that nothing says one of can all be true, unless there is something else in the other case.
    let is_choice = is_switch
        || first_true
        || lead.is_whole
        || subject.is_some()
        || all
            .iter()
            .flatten()
            .any(|part| is_otherwise(part) || part.starts_with("Otherwise") || part.starts_with("Else"));
    let or = |parts: &[Text], between: &str| match parts {
        [one] => one.clone(),
        [one, two] => Text::of(&[one, &" or ", two]),
        [more @ .., last] => Text::of(&[&Text::join(more, between), &", or ", last]),
        [] => Text::default(),
    };
    let mut out = Vec::new();
    for (i, (case, parts)) in cases.into_iter().zip(all).enumerate() {
        let start = if i == 0 || !is_choice { "If " } else { "Otherwise, if " };
        let text = if is_last(&parts) {
            Text::of(&[&"Otherwise:", &case.text.nothing()])
        } else if let Some(conditions) = parts.iter().map(condition).collect::<Option<Vec<Text>>>() {
            // Several cases in a row: `↪ If a ↪ If b`.
            Text::of(&[&start, &Text::join(&conditions, ", or if "), &":"])
        } else if let (Some(subject), false) = (&subject, own) {
            Text::of(&[&start, &about(subject, lead.relation, &parts, &or), &":"])
        } else {
            Text::of(&[&start, &Text::join(&parts, ", or if "), &":"])
        };
        let mut body = case.body;
        let is_only = body.len() == 1;
        if let (Some(takes), Some(last)) = (&lead.takes, body.last_mut())
            && let Some(value) = value(last, takes, is_only)
        {
            last.text = Text::of(&[takes, &" ", &value, &"."]);
        }
        out.push(Step { label: None, text, body });
    }
    out
}

/// “_x_ is a, b or c”, “_x_ is in the range a to b”, “_object_ is a `Blob` object”.
fn about(
    subject: &Text,
    relation: Option<&str>,
    values: &[Text],
    or: &dyn Fn(&[Text], &str) -> Text,
) -> Text {
    if let Some(relation) = relation {
        return Text::of(&[subject, &relation, &or(values, ", ")]);
    }
    // “the range _codePoint_ is in”
    if let Some(name) = subject.strip_prefix("the range ").and_then(|rest| rest.strip_suffix(" is in")) {
        return Text::of(&[&subject.piece(name), &" is in the range ", &or(values, ", ")]);
    }
    // “If _x_: ↪ is present ↪ is not present”
    if values.iter().all(|value| has_verb(value)) {
        let values: Vec<Text> = values.iter().map(|value| Text::of(&[subject, &" ", value])).collect();
        return or(&values, ", ");
    }
    // What an object is an instance of.
    let is_alias = |text: &str| {
        text.strip_prefix('_')
            .and_then(|rest| rest.strip_suffix('_'))
            .is_some_and(|name| name.chars().all(|c| c.is_ascii_alphanumeric()))
    };
    let is_interface = |value: &str| {
        let name = value.strip_prefix('`').and_then(|rest| rest.strip_suffix('`'));
        name.is_some_and(|name| {
            name.starts_with(|c: char| c.is_ascii_uppercase())
                && name.chars().any(|c| c.is_ascii_lowercase())
                && name.chars().all(|c| c.is_ascii_alphanumeric())
        })
    };
    let kinds = ["'s type", "'s class", "'s interface"];
    let object = subject
        .strip_prefix("the type of ")
        .or_else(|| kinds.iter().find_map(|kind| subject.strip_suffix(kind)));
    let object = object.map_or_else(|| subject.clone(), |rest| subject.piece(rest));
    let is_object = is_alias(&object) && values.iter().all(|value| is_interface(value));
    let value = |value: &Text| match &**value {
        _ if is_object => Text::of(&[
            &if value[1..].starts_with(['A', 'E', 'I', 'O']) { "an " } else { "a " },
            value,
            &" object",
        ]),
        // “↪ A character token that is …”, “↪ An end tag whose …”
        words if words.starts_with("A ") || words.starts_with("An ") => value.small(),
        _ => value.clone(),
    };
    let values: Vec<Text> = values.iter().map(value).collect();
    Text::of(&[if is_object { &object } else { subject }, &" is ", &or(&values, ", ")])
}

/// A sentence that says that a list has the items of a new thing, each with its value, up to the words that say so.
fn gives_items(intro: &Text) -> Option<Text> {
    let things = [
        "properties",
        "items",
        "arguments",
        "attributes",
        "options",
        "keys",
        "members",
        "entries",
        "fields",
        "contents",
        "pairs",
        "set",
        "parameters",
        "values",
    ];
    let words = intro.trim_end_matches([':', '.', ' ']);
    let is_start = |at: usize| Some(intro.slice(0, words[..at].trim_end_matches([',', ' ']).len()));
    for end in [" initialized as follows", " whose properties are set as follows", " with", " as follows"] {
        if let Some(rest) = words.strip_suffix(end) {
            // “with its attributes initialized as follows” (CSP §5.5), “Set _c_'s properties as follows” (Credential Management §3.3.5)
            let its =
                [", with its ", " with its ", ", with their ", " with their ", ", with its keys", " whose "]
                    .iter()
                    .filter_map(|its| rest.rfind(its))
                    .max();
            let its = its.filter(|at| things.iter().any(|thing| rest[*at..].contains(thing)));
            let is_new = [" a new ", " new ", " a map", " a struct", " a cache entry", " with"]
                .iter()
                .any(|new| rest.contains(new))
                && end != " as follows";
            let sets = rest.starts_with("Set ") && rest.ends_with("'s properties");
            return match (its, is_new, sets) {
                (Some(at), ..) => is_start(at),
                (None, true, _) => is_start(rest.len()),
                (None, _, true) => is_start(rest.len() - "'s properties".len()),
                _ => None,
            };
        }
    }
    if let Some(at) = words.find(" be the following ").filter(|_| intro.starts_with("Let _")) {
        // “Let _readRequest_ be the following read request.” (Fetch §2.2.4)
        let thing = intro.slice(at + " be the following ".len(), words.len());
        return (thing.split(' ').count() <= 3)
            .then(|| Text::of(&[&intro.slice(0, at), &" be a new ", &thing]));
    }
    let starts = [
        " with the following ",
        " with these ",
        " with the ",
        " with ",
        " with its ",
        " with their ",
        " of the following ",
        " whose ",
    ];
    let found = starts
        .iter()
        .filter_map(|start| Some((words.rfind(start)?, start.len())))
        .max_by_key(|(at, len)| (*at, *len));
    let (at, len) = found?;
    let rest = words[at + len..].trim_end_matches(" are");
    let rest: Vec<&str> = rest.split([' ', '/', ',']).filter(|word| !word.is_empty()).collect();
    let ends = intro.trim_end().ends_with(':') || words.ends_with(" are");
    let start = (rest.len() <= 7 && rest.iter().any(|word| things.contains(word)) && ends)
        .then(|| is_start(at))
        .flatten()?;
    // “Let _readRequest_ be a read request with the following items:” (Streams §4.9.1) makes one too.
    let is_named = start.starts_with("Let _") && !start.contains(" new ");
    Some(
        match [" be a ", " be an "]
            .iter()
            .find_map(|be| Some((start.find(be).filter(|_| is_named)?, be.len())))
        {
            Some((at, len)) => {
                Text::of(&[&start.slice(0, at), &" be a new ", &start.slice(at + len, start.len())])
            }
            None => start,
        },
    )
}

/// The items of a new thing on one line, `{ URL → _url_ ⁏ method → `GET` }`, or nothing when one of them has steps.
fn items_on_a_line(cases: &[Step]) -> Option<Text> {
    let item = |case: &Step| {
        let name = Text::join(&parts(&case.text), " and ");
        let is_algorithm =
            name.contains(", given ") || name.ends_with(" steps") || name.ends_with(" algorithm");
        let value = match case.body.as_slice() {
            [only] if only.body.is_empty() && !only.text.ends_with(':') && !is_algorithm => &only.text,
            _ => return None,
        };
        // The full stop of a value that is no sentence.
        let end = value.strip_suffix('.').filter(|rest| !rest.contains(". ")).map_or(value.len(), str::len);
        Some(Text::of(&[&name, &" → ", &value.slice(0, end)]))
    };
    let items = cases.iter().map(item).collect::<Option<Vec<Text>>>()?;
    Some(Text::of(&[&"{ ", &Text::join(&items, " ⁏ "), &" }"]))
}

/// The algorithms that something new has, after the step that makes it: “Let _readRequest_ be a new read request with the following items:
/// ↪ chunk steps, given _chunk_” (Streams §4.2.5) goes on with `_readRequest_'s chunk steps, given _chunk_, are these steps:`.
fn algorithms_of(name: &str, cases: Vec<Step>) -> Vec<Step> {
    let step = |case: Step| {
        let item = Text::join(&parts(&case.text), " and ");
        // A sentence of the item can say what the algorithm is given, as those of Observable §2.3.2 do.
        let passed = if item.contains(", given ") { None } else { passed_in(&case.body) };
        let item = passed
            .map_or_else(|| item.clone(), |passed| Text::of(&[&item, &", given _", &passed.as_str(), &"_"]));
        let end = if item.contains(", given ") { ", are these steps:" } else { " are these steps:" };
        Step { label: None, text: Text::of(&[&name, &"'s ", &item, &end]), ..case }
    };
    cases.into_iter().map(step).collect()
}

/// The name in “the passed in _value_”, in some steps or those under them.
fn passed_in(steps: &[Step]) -> Option<String> {
    let of = |text: &Text| {
        text.split_once("the passed in _")
            .and_then(|(_, rest)| rest.split_once('_'))
            .map(|(name, _)| name.to_string())
    };
    steps.iter().find_map(|step| of(&step.text).or_else(|| passed_in(&step.body)))
}

/// Cases as steps after each other: `If ↪ …:`, `Otherwise, if ↪ …:`, `Otherwise:`.
fn one_of(subject: &Text, cases: Vec<Step>) -> Vec<Step> {
    let step = |(i, case): (usize, Step)| {
        let parts = parts(&case.text);
        let said = Text::of(&[&CASE, &Text::join(&parts, " ↪ ")]);
        let text = match i {
            _ if matches!(parts.as_slice(), [one] if is_otherwise(one)) => {
                Text::of(&[&"Otherwise:", &case.text.nothing()])
            }
            0 => Text::of(&[&"If ", subject, &said, &":"]),
            _ => Text::of(&[&"Otherwise, if ", subject, &said, &":"]),
        };
        Step { label: None, text, ..case }
    };
    cases.into_iter().enumerate().map(step).collect()
}

#[cfg(test)]
mod tests {
    use crate::whatwg::{Standard, show};

    /// The steps of an algorithm that has one step with this in it.
    fn shown(inside: &str) -> String {
        let page = Standard::parse(&format!("<p>To <dfn id=a>a</dfn>:<ol><li>{inside}<li><p>Return.</ol>"))
            .expect("the page reads");
        let mut out = String::new();
        show(&page.algorithm("a").expect("it is there").steps, 0, &mut out);
        out
    }

    /// spec 020 FR1: the cases say what they are about, and the step in front keeps its place.
    #[test]
    fn cases_say_their_subject() {
        let cases = "<dl class=switch><dt>\"<code>a</code>\"<dt>\"<code>b</code>\":<dd><p>Return 1.</p><dt>Otherwise,<dd><ol><li>Let <var>y</var> be 2.</ol></dl>";
        let under =
            "  If _x_ is *\"a\"* or *\"b\"*:\n    Return 1.\n  Otherwise:\n    Let _y_ be 2.\nReturn.\n";
        for (said, step) in [
            ("Switch on <var>x</var>:", "Switch on _x_: ↪"),
            (
                "Switch on <var>x</var> and run the associated steps:",
                "Switch on _x_ and run the associated steps: ↪",
            ),
            (
                "Do the following, depending on the value of <var>x</var>:",
                "Do the following, depending on the value of _x_: ↪",
            ),
            ("If <var>x</var> is:", "If _x_ is: ↪"),
            (
                "If <var>p</var> is null, then switch on <var>x</var>:",
                "If _p_ is null, then switch on _x_: ↪",
            ),
        ] {
            assert_eq!(shown(&format!("<p>{said}</p>{cases}")), format!("{step}\n{under}"));
        }
    }

    /// spec 020 FR1: a table whose cells have steps, one for each value of two things, is a case for each row with one for each column.
    #[test]
    fn a_table_of_steps_is_cases_by_row_and_column() {
        let table = "<p>Run the steps in the cell of the following table whose column header matches <var>m</var> and whose row header matches \
                     <var>x</var>:</p><table><tr><td><th>none<th>1 or 2<tr><th>\"<code>a</code>\"<td><ol><li>Let <var>y</var> be 1.<li>Return \
                     <var>y</var>.</ol><td>Return null.<tr><th>\"<code>b</code>\", if <var>p</var> is null<td>Return 3.<td>Return null.\
                     <tr><th>An unsupported value*<td>Return 4.<td>Return 5.</table><p class=tablenote><small>* For example, 7.</small></p>";
        let row = |first: &str, one: &str, two: &str| {
            format!("  {first}\n    If _m_ is none:\n{one}    Otherwise, if _m_ is 1 or 2:\n      {two}\n")
        };
        let rows = [
            row("If _x_ is *\"a\"*:", "      Let _y_ be 1.\n      Return _y_.\n", "Return null."),
            row("Otherwise, if _x_ is *\"b\"*, and _p_ is null:", "      Return 3.\n", "Return null."),
            row("Otherwise:", "      Return 4.\n", "Return 5."),
        ];
        let step = "Run the steps in the cell of the following table whose column header matches _m_ and whose row header matches _x_: ↪";
        assert_eq!(shown(table), format!("{step}\n{}Return.\n", rows.concat()));
        // A table without steps in it is a part of the words.
        assert!(
            shown("<p>Return what the table has:</p><table><tr><th>a<td>Return 1.</table>")
                .contains("| Return 1. |")
        );
    }

    /// spec 020 FR1: what a step with cases has left to say.
    #[test]
    fn what_is_left() {
        let left = |text: &str| super::left(&text.into()).map(|left| left.map(|left| left.to_string()));
        assert_eq!(left("Switch on _x_: ↪"), Some(None));
        assert_eq!(left("If _p_ is null, then switch on _x_: ↪"), Some(Some("If _p_ is null:".to_string())));
        assert_eq!(
            left("Remove _y_ from _z_. Switch on _x_'s type: ↪"),
            Some(Some("Remove _y_ from _z_.".to_string()))
        );
        assert_eq!(left("Switch on _x_:"), None);
    }

    /// spec 020 FR1: what the cases are about can be in a sentence before the last one, and in the words of the cases.
    #[test]
    fn subjects_in_other_places() {
        let page = "<p>Keep running the following by switching on <var>state</var>. Otherwise, increase <var>i</var> by 1.</p><dl class=switch><dt>A state<dd>Return 1.</dl>";
        assert_eq!(
            shown(page),
            "Keep running the following by switching on _state_. Otherwise, increase _i_ by 1. ↪\n  If _state_ is a state:\n    Return 1.\nReturn.\n"
        );
        let page =
            "<p>If the user:</p><dl class=switch><dt>is there<dd>Return 1.<dt>is not there<dd>Return 2.</dl>";
        assert_eq!(
            shown(page),
            "If the user …: ↪\n  If the user is there:\n    Return 1.\n  Otherwise, if the user is not there:\n    Return 2.\nReturn.\n"
        );
        assert_eq!(super::left(&"If the user …: ↪".into()), Some(None));
        // A condition of its own, with other conditions under it.
        let page = "<p>If <var>x</var> is empty:</p><dl class=switch><dt>If <var>y</var> is null<dd>Return 1.<dt>Otherwise<dd>Return 2.</dl>";
        assert_eq!(
            shown(page),
            "If _x_ is empty: ↪\n  If _y_ is null:\n    Return 1.\n  Otherwise:\n    Return 2.\nReturn.\n"
        );
        assert_eq!(super::left(&"If _x_ is empty: ↪".into()), Some(Some("If _x_ is empty:".into())));
    }

    /// spec 020 FR1: a value for each case is the value of what the step in front defines.
    #[test]
    fn values_by_case() {
        let page = "<p>Let <var>x</var> be determined as follows:</p><dl class=switch><dt>If <var>y</var> is null<dd>The value of <var>z</var>.\
                    <dt>Otherwise<dd><p><var>x</var> is 1</p></dl>";
        assert_eq!(
            shown(page),
            "Let _x_ be determined as follows: ↪\n  If _y_ is null:\n    Let _x_ be the value of _z_.\n  Otherwise:\n    Let _x_ be 1.\nReturn.\n"
        );
    }

    /// spec 020 FR1: the items of a new thing are on its line.
    #[test]
    fn items_of_a_new_thing() {
        let items = "<dl><dt>method<dd>`<code>GET</code>`<dt>client<dd>Null.</dl>";
        for said in [
            "Let <var>x</var> be a new request, initialized as follows:",
            "Let <var>x</var> be a new request whose items are:",
            "Let <var>x</var> be a new request, with:",
        ] {
            assert_eq!(
                shown(&format!("<p>{said}</p>{items}")),
                "Let _x_ be a new request, with { method → ``GET`` ⁏ client → Null }.\nReturn.\n"
            );
        }
        let steps = "<p>Let <var>x</var> be a new read request with the following items:</p><dl><dt>chunk steps, given <var>y</var><dd><ol><li>Return <var>y</var>.</ol></dl>";
        assert_eq!(
            shown(steps),
            "Let _x_ be a new read request with the following items: ↪\n  _x_'s chunk steps, given _y_, are these steps:\n    Return _y_.\nReturn.\n"
        );
        assert_eq!(
            super::left(&"Let _x_ be a new read request with the following items: ↪".into()),
            Some(Some("Let _x_ be a new read request.".into()))
        );
    }

    /// spec 020 FR1: what an item says after the list of its condition is under the condition too, and another case is not.
    #[test]
    fn what_follows_the_steps_of_a_condition() {
        let page = "<p>If <var>x</var> is null:</p><ol><li><p>Let <var>y</var> be 1.</ol><p>Return 2.";
        assert_eq!(shown(page), "If _x_ is null:\n  Let _y_ be 1.\n  Return 2.\nReturn.\n");
        let page =
            "<p>If <var>x</var> is null:</p><ol><li><p>Let <var>y</var> be 1.</ol><p>Otherwise, return 2.";
        assert_eq!(shown(page), "If _x_ is null:\n  Let _y_ be 1.\nOtherwise, return 2.\nReturn.\n");
    }
}
