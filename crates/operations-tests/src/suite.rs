//! The suite `operations` (`tests/operations/README.md`). A case is `shapes/7`, the seventh of `tests/operations/shapes.js`, and says its name when it is wrong.
//!
//! **When a case is wrong.** It shows something else than all browsers. Where they differ it is enough that one of them shows the same: what the others do is a line of `docs/disagreements.md`. A case that only
//! asks our steps has no browser beside it: it is right when no step of it stops and the case throws nothing, as it does when they give something else than the text asks for. `held/<name>` is something that has to be so of the steps, by its name in the tests beside `lean/Run/OperationsMain.lean`.

use anyhow::{Context as _, Result, ensure};
use conformance::{Case, Inputs, Status, Suite, Verdict, excerpt};
use serde_json::{Value, json};

use crate::answers::{self, BROWSERS};
use crate::same::{first_difference, is_same};

/// Where the scripts are, and what the browsers show for them, from the project's `tests/`.
const SCRIPTS: &str = "operations";
pub const ANSWERS: &str = "operations/answers";

/// What a browser runs the scripts with, and no script of cases.
const PAGE: &str = "page.js";

/// What no browser is asked, and has to be so of the steps for drawings: the names in the tests beside `lean/Run/OperationsMain.lean`. The program refuses one that it doesn't have.
/// spec 065 FR8, FR9, FR11, FR12; spec 023 FR10; spec 005 FR13: what is drawn on a canvas and the gradients, strokes and arcs of one, beside the bytes that engines gave for them; where a path has vertices;
/// and that a mistake in either is noticed.
const HELD: [&str; 41] = [
    "drawings_are_those_of_two_engines",
    "patterns_are_repeated",
    "gradients_are_even",
    "strokes_are_those_of_the_engines",
    "smoothed_strokes_are_near",
    "radial_gradients_are_those_of_the_engines",
    "arcs_are_those_of_the_browsers",
    "cones_are_those_of_the_browsers",
    "vectors_turn_the_axis_to_themselves",
    "exchanged_coordinates_are_noticed",
    "a_scale_is_no_rotation",
    "functions_have_the_matrices_of_the_texts",
    "another_matrix_is_noticed",
    "a_percentage_in_a_calculation_is_one_of_the_box",
    "another_size_of_the_box_is_noticed",
    "matrices_come_back_from_their_parts",
    "another_way_back_is_noticed",
    "values_in_a_list_are_looked_into",
    "a_list_that_is_not_looked_into_is_noticed",
    "glyphs_with_the_same_properties_are_kerned",
    "vertices_behind_a_closepath",
    "a_second_vertex_is_noticed",
    "the_first_line_is_noticed",
    "intervals_are_those_of_the_text",
    "intervals_stay_when_they_are_looked_at_again",
    "wrong_intervals_are_noticed",
    "those_that_begin_together_have_an_order",
    "wrong_orders_are_noticed",
    "late_begins_are_those_of_the_text",
    "wrong_late_begins_are_noticed",
    "metrics_are_from_the_lines_of_the_text",
    "wrong_lines_are_noticed",
    "animated_values_are_those_of_the_text",
    "wrong_animated_values_are_noticed",
    "letters_stand_where_their_attributes_say",
    "wrong_places_are_noticed",
    "places_and_times_are_those_of_the_grammar",
    "wrong_places_and_times_are_noticed",
    "tokens_are_between_commas",
    "sizes_are_those_of_css_images",
    "wrong_sizes_are_noticed",
];

pub struct Operations;

fn judge(expected: &Value, answer: &Value) -> Verdict {
    let name = expected["name"].as_str().unwrap_or_default();
    let said = |status, why: String| Verdict { status, why: excerpt(&format!("“{name}” {why}")) };
    if expected["held"] == true {
        return match answer["holds"].as_bool() {
            Some(true) => Verdict::pass(),
            Some(false) => said(Status::Fail, "is not so".into()),
            None => said(Status::Crash, "has no answer that can be read".into()),
        };
    }
    let Some(ours) = answer["shows"].as_str() else {
        let why = answer["stopped"].as_str().unwrap_or("no answer that can be read");
        return said(Status::Crash, format!("stops: {why}"));
    };
    let Some(shown) = expected["shown"].as_array() else {
        // A case without a browser asks our steps, and throws when they give something else than the text asks for.
        return if ours.starts_with("throws ") { said(Status::Fail, ours.into()) } else { Verdict::pass() };
    };
    let shown: Vec<&str> = shown.iter().filter_map(Value::as_str).collect();
    if shown.iter().any(|theirs| is_same(ours, theirs)) {
        return Verdict::pass();
    }
    let differences: Vec<String> = BROWSERS
        .iter()
        .zip(&shown)
        .filter_map(|(browser, theirs)| {
            let (at, own, other) = first_difference(ours, theirs)?;
            Some(format!("{own} and not {other} at {at} ({browser})"))
        })
        .collect();
    said(Status::Fail, format!("shows {}", differences.join(", ")))
}

impl Suite for Operations {
    fn name(&self) -> &str {
        "operations"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let folder = inputs.own().join(SCRIPTS);
        let mut scripts = Vec::new();
        for entry in std::fs::read_dir(&folder).with_context(|| format!("reading {}", folder.display()))? {
            let path = entry?.path();
            let is_a_script = path.extension().is_some_and(|ending| ending == "js");
            if is_a_script && !path.ends_with(PAGE) {
                scripts.push(path);
            }
        }
        scripts.sort();
        let mut all = Vec::new();
        for path in scripts {
            let script = path.file_stem().and_then(|name| name.to_str()).context("a script has a name")?;
            let answers = inputs.own().join(ANSWERS).join(format!("{script}.txt"));
            let text = std::fs::read_to_string(&answers).with_context(|| {
                format!("no browser was asked for {script}: reading {}", answers.display())
            })?;
            let cases = answers::read(&text).with_context(|| format!("in {}", answers.display()))?;
            for (i, (name, shown)) in cases.into_iter().enumerate() {
                all.push(Case {
                    id: format!("{script}/{}", i + 1),
                    request: json!({ "script": path, "case": name }),
                    expected: json!({ "name": name, "shown": shown }),
                });
            }
        }
        ensure!(!all.is_empty(), "there is no script in {}", folder.display());
        all.extend(HELD.iter().map(|name| Case {
            id: format!("held/{name}"),
            request: json!({ "held": name }),
            expected: json!({ "name": name, "held": true }),
        }));
        Ok(all)
    }

    /// The program keeps the realm behind each script that it has read (`Run.OperationsMain`): one takes 1 to 35 s.
    fn begins_with(&self, case: &Case) -> Option<String> {
        case.request["script"].as_str().map(str::to_string)
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        judge(&case.expected, answer)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 023 FR14: it is enough to show what one browser does, a case without a browser has to come to its end, and an answer that is none is no pass.
    #[test]
    fn a_case_is_held_to_the_browsers() {
        let said = |expected: &Value, answer: Value| {
            let verdict = judge(expected, &answer);
            format!("{} {}", verdict.status.name(), verdict.why)
        };
        let expected = json!({ "name": "one", "shown": ["1", "1", "2"] });
        assert_eq!(said(&expected, json!({ "shows": "1" })), "pass ");
        assert_eq!(said(&expected, json!({ "shows": "2" })), "pass ");
        assert_eq!(
            said(&expected, json!({ "shows": "3" })),
            "fail “one” shows 3 and not 1 at 0 (chromium), 3 and not 1 at 0 (firefox), 3 and not 2 at 0 (webkit)"
        );
        assert_eq!(said(&expected, json!({ "stopped": "stuck" })), "crash “one” stops: stuck");
        assert_eq!(said(&expected, json!({})), "crash “one” stops: no answer that can be read");
        let own = json!({ "name": "two", "shown": null });
        assert_eq!(said(&own, json!({ "shows": "anything" })), "pass ");
        assert_eq!(said(&own, json!({ "stopped": "stuck" })), "crash “two” stops: stuck");
        assert_eq!(said(&own, json!({ "shows": "throws Error: 1" })), "fail “two” throws Error: 1");
        // What has to be so of the steps: only a yes is one.
        let held = json!({ "name": "three", "held": true });
        assert_eq!(
            [json!({ "holds": true }), json!({ "holds": false }), json!({ "shows": "true" })]
                .map(|answer| said(&held, answer)),
            ["pass ", "fail “three” is not so", "crash “three” has no answer that can be read"]
        );
    }
}
