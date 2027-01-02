//! The suite `idl` (`tests/idl/README.md`). Its cases are
//!
//! * `window/URL`: what is under a name of the global object, path by path, beside what the browsers have there;
//! * `names/window`: which names there are;
//! * `expressions/calls/3`: an expression of `expressions.txt`;
//! * `held/<name>`: something that has to be so of a realm and that no browser is asked, by its name in `lean/Run/InterfacesTest.lean`;
//! * `profiles/<name>/<profile>`: a case of `tests/profiles/webidl/`, an expression too, for each profile that it names (spec 004 FR20).
//!
//! **When a name is wrong.** We have something at a path where every browser that has the name has something else, or nothing; or we lack what each of them has, and the IDL of our texts declares it. Where the browsers
//! differ it is enough that one of them does as we do: what the others do is a line of `docs/disagreements.md`. A member that all browsers have and that none of our texts declares is one of another text, which
//! isn't here yet, so the name is skipped for that, and only when nothing else is wrong with it.

use std::collections::BTreeSet;
use std::path::Path;

use anyhow::{Context as _, Result, ensure};
use conformance::{Case, GIVEN, Given, Inputs, Status, Suite, Verdict, excerpt};
use serde::Deserialize as _;
use serde_json::{Value, json};

use crate::answers::{self, EXPRESSIONS, Named, Names, SCOPES, Who, below, pairs};

/// Where the answers are, the script that asks for them, and the cases of the profiles, from the project's `tests/`.
const ANSWERS: &str = "idl";
const OBJECTS: &str = "idl/objects.js";
const PROFILES: &str = "profiles/webidl";

/// The profile that does as the texts say: the one that there is.
const STANDARD: &str = "standard";

/// What no browser is asked by the page of the suite, and has to be so of a realm: the names in `Run.InterfacesTest`, `Run.FetchTest`, `Run.ReflectingTest`, `Run.StreamsTest`, `Run.StructuredTest`, `Run.HandlersTest`, `Run.WindowTest`, `Run.TimersTest`, `Run.MessagesTest`, `Run.ClicksTest`, `Run.FocusTest`, `Run.TimeTest` and `Run.ParserTest`. The program refuses one that they don't have.
/// spec 013 FR5, spec 016 FR5: the functions that only a table of WebAssembly refers to, the task source that `WebAssembly.compile` does not provide, and what ECMAScript modules ask of the class `Module`; spec 020 FR1, spec 002 FR1: what DOM and Fetch were corrected for, and Fetch's own tables; spec 020 FR1: headers and
/// responses that a script makes, and programs with streams, with clones of values, with event handlers, with timers, with messages, with clicks, with the focus and about the window; spec 020 FR2: what Web IDL was corrected for, and an extended attribute at a part of an interface.
const HELD: &[&str] = &[
    "a_page_keeps_the_functions_of_a_table",
    "names_of_attributes_in_a_processing_instruction",
    "equal_nodes",
    "headers_and_responses",
    "a_page_has_an_address",
    "walkers_and_imports",
    "a_listener_that_throws_is_told",
    "a_fired_event_has_its_attributes",
    "a_slotchange_bubbles",
    "an_uncaptured_error_is_in_its_event",
    "a_task_source_need_not_be_provided",
    "an_iterator_without_a_return_method_closes",
    "a_name_comes_before_an_attribute",
    "a_module_is_a_source",
    "an_instance_is_of_a_namespace",
    "a_union_keeps_the_attributes_of_its_types",
    "a_source_of_bytes_has_the_length_of_now",
    "a_memory_is_what_everyone_writes",
    "what_engines_agree_on",
    "webassembly_catches_no_trap",
    "a_wait_needs_an_agent_that_can_suspend",
    "steps_in_parallel_have_a_realm",
    "a_rejected_promise_ends_no_program",
    "quoted_strings_and_lists",
    "ranges_and_encodings",
    "names_of_parts",
    "locations",
    "cors_and_credentials",
    "preflights",
    "overridden_fetches",
    "what_requests_have",
    "aborted_with_a_filtered_response",
    "strings_reflect",
    "nullable_strings_reflect",
    "booleans_and_token_lists_reflect",
    "numbers_reflect",
    "doubles_reflect",
    "scalar_value_strings_reflect",
    "elements_reflect",
    "a_stream_is_read_to_its_end",
    "pipes_and_transforms",
    "a_pipe_is_aborted",
    "a_stream_is_iterated",
    "byte_streams_are_filled_and_read",
    "a_stream_is_teed",
    "a_writer_writes",
    "steps_of_microtasks_have_a_realm",
    "a_handler_gives_a_promise",
    "a_body_has_its_bytes",
    "what_nobody_gives_is_undefined",
    "what_a_stream_makes_is_of_its_realm",
    "rejections_wait_to_be_told",
    "a_body_that_is_a_stream",
    "values_are_cloned",
    "what_cannot_be_cloned",
    "errors_are_cloned",
    "buffers_are_cloned_and_transferred",
    "objects_of_the_platform_are_cloned",
    "clones_are_of_the_realm_of_this",
    "handlers_run_in_their_turn",
    "texts_are_functions",
    "handlers_of_a_window",
    "a_window_has_itself",
    "what_a_program_sets_of_a_window",
    "timers_fire_in_order",
    "timers_are_cleared",
    "a_timer_can_have_a_text",
    "microtasks_take_their_turn",
    "rejections_are_told",
    "another_queue_may_go_first",
    "deep_timers_wait_longer",
    "a_signal_times_out",
    "messages_come_in_order",
    "a_port_waits_until_it_starts",
    "closed_ports_are_silent",
    "a_port_can_be_sent",
    "a_message_is_made_first",
    "what_a_message_can_hold",
    "streams_can_be_sent",
    "channels_of_a_name",
    "a_window_gets_messages",
    "events_of_messages_can_be_made",
    "events_of_a_user_interface_can_be_made",
    "events_are_initialized_again",
    "modifiers_of_an_event",
    "tilts_and_angles",
    "a_click_by_a_program",
    "clicks_on_checkboxes",
    "groups_of_radio_buttons",
    "labels_and_their_controls",
    "details_open_and_close",
    "handlers_without_a_window",
    "an_event_tells_of_an_activation",
    "clicks_of_other_buttons",
    "what_a_listener_takes_away",
    "what_a_listener_gives",
    "the_body_is_active_at_first",
    "the_events_of_the_focus",
    "listeners_that_move_the_focus",
    "what_can_have_the_focus",
    "blur_works_at_whatever_has_the_focus",
    "the_focus_in_a_shadow_tree",
    "the_focus_of_an_image_map",
    "what_can_be_edited",
    "what_is_hidden_has_no_focus",
    "performance_has_the_time_of_its_page",
    "the_clock_goes_on_with_the_timers",
    "an_attribute_comes_once",
    "a_style_block_is_updated_when_its_element_is_connected",
    "a_select_disables_what_is_its_own",
    "bodies_go_through_others",
    "clones_of_checkboxes",
    "levels_of_headings",
];

pub struct Idl;

fn read(path: &Path) -> Result<String> {
    std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))
}

fn names(own: &Path, scope: &str) -> Result<Names> {
    let path = own.join(ANSWERS).join(format!("{scope}.txt"));
    answers::read(&read(&path)?).with_context(|| format!("in {}", path.display()))
}

/// The interface of the global object of a scope.
fn global(scope: &str) -> &'static str {
    if scope == SCOPES[0] { "Window" } else { "DedicatedWorkerGlobalScope" }
}

/// What the program is asked: an expression in a realm where `objects.js` has run.
fn request(own: &Path, scope: &str, expression: &str, name: Option<&str>) -> Result<Value> {
    let script = own.join(OBJECTS);
    let script = script.to_str().context("a path that is not UTF-8")?;
    Ok(json!({ "global": global(scope), "script": script, "expression": expression, "name": name }))
}

/// The cases of `tests/profiles/webidl/`, each once for a profile.
fn of_profiles(own: &Path) -> Result<Vec<Case>> {
    let folder = own.join(PROFILES);
    let mut all = Vec::new();
    for entry in std::fs::read_dir(&folder).with_context(|| format!("reading {}", folder.display()))? {
        let path = entry?.path();
        let name = path.file_stem().and_then(|name| name.to_str()).context("a file has a name")?;
        ensure!(path.extension().is_some_and(|ending| ending == GIVEN), "{} is no case", path.display());
        let given = Given::read(&read(&path)?).with_context(|| name.to_string())?;
        for (profile, gives) in &given.gives {
            all.push(Case {
                id: format!("profiles/{name}/{profile}"),
                request: request(own, SCOPES[0], &given.input, None)?,
                expected: json!({ "gives": gives.join("\n"), "notYet": given.not_yet.contains(profile) }),
            });
        }
        ensure!(given.gives.contains_key(STANDARD), "{name} does not say what the text gives");
    }
    Ok(all)
}

/// A list of names, as the end of a sentence.
fn listed(names: &[&str]) -> String {
    let quoted: Vec<String> = names.iter().take(8).map(|name| format!("`{name}`")).collect();
    let more = names.len().saturating_sub(quoted.len());
    if more == 0 { quoted.join(", ") } else { format!("{} and {more} more", quoted.join(", ")) }
}

/// The member that a path below a name is about: `host` of `.prototype.host`, and none for what Web IDL gives an object besides its members.
fn member(path: &str) -> Option<&str> {
    let name = path.rsplit_once('.')?.1;
    let is_member = !name.ends_with(']')
        && !name.ends_with("'s prototype")
        && !["length", "name", "prototype", "constructor"].contains(&name);
    is_member.then_some(name)
}

/// How a name of ours is beside that of the browsers. `declares` has the names that our texts declare under it, if one of them declares it.
fn compare(own: &Named, ours: &[(&str, &str)], declares: Option<&BTreeSet<&str>>) -> Verdict {
    let skipped = |why: String| Verdict { status: Status::Skip, why: excerpt(&why) };
    if ours.is_empty() {
        return match declares {
            None => skipped("no text here declares it yet".to_string()),
            Some(_) if own.who == Who::ALL => Verdict::fail("it is not there, and our texts declare it"),
            Some(_) => Verdict::pass(),
        };
    }
    for (path, value) in ours {
        let Some(values) = own.facts.get(*path) else {
            return Verdict::fail(excerpt(&format!("no browser has `{path}`, {value}")));
        };
        // One that has the name and nothing there does otherwise than we do, too.
        if !values.contains_key(*value) {
            let theirs: Vec<String> = values.iter().map(|(value, who)| format!("{value} in {who}")).collect();
            return Verdict::fail(excerpt(&format!("`{path}` is {value}, and {}", theirs.join(", "))));
        }
    }
    let has: BTreeSet<&str> = ours.iter().map(|(path, _)| *path).collect();
    let missing =
        own.facts.keys().filter(|path| !has.contains(path.as_str()) && own.who_has(path) == own.who);
    let (mut lost, mut others) = (Vec::new(), Vec::new());
    for path in missing {
        match member(path) {
            Some(name) if declares.is_none_or(|all| !all.contains(name)) => others.push(name),
            // What the members of other texts bring besides themselves: the list of those that a `with` doesn't see, and what an iterable declaration has.
            None if path.contains("[@@unscopables]") => {}
            _ => lost.push(path.as_str()),
        }
    }
    if !lost.is_empty() {
        return Verdict::fail(excerpt(&format!("it lacks {}, which every browser has", listed(&lost))));
    }
    if !others.is_empty() {
        others.dedup();
        return skipped(format!("no text here declares {}", listed(&others)));
    }
    Verdict::pass()
}

/// What an answer says that the expression gives, if it came to that.
fn given(answer: &Value) -> Result<&str, Verdict> {
    answer["gives"].as_str().ok_or_else(|| Verdict {
        status: Status::Crash,
        why: excerpt(answer["stopped"].as_str().unwrap_or("no answer that can be read")),
    })
}

/// A value that the expression has written as JSON: a String, which is shown with its quotes.
fn written(gives: &str) -> Option<Value> {
    serde_json::from_str(&serde_json::from_str::<String>(gives).ok()?).ok()
}

fn judge(case: &Case, answer: &Value) -> Result<Verdict, Verdict> {
    if case.id.starts_with("held/") {
        return Ok(match answer["holds"].as_bool() {
            Some(true) => Verdict::pass(),
            Some(false) => Verdict::fail("it is not so of our realm"),
            None => Verdict { status: Status::Crash, why: "no answer that can be read".into() },
        });
    }
    let gives = given(answer)?;
    let unread = || Verdict { status: Status::Crash, why: excerpt(&format!("it gives {gives}")) };
    let (kind, rest) = case.id.split_once('/').ok_or_else(unread)?;
    match kind {
        "names" => {
            let known: BTreeSet<&str> =
                case.expected.as_array().into_iter().flatten().filter_map(Value::as_str).collect();
            let ours = written(gives).ok_or_else(unread)?;
            let ours: Vec<&str> = ours.as_array().into_iter().flatten().filter_map(Value::as_str).collect();
            let own: Vec<&str> = ours.iter().copied().filter(|name| !known.contains(name)).collect();
            match (ours.is_empty(), own.is_empty()) {
                (true, _) => Err(unread()),
                (_, true) => Ok(Verdict::pass()),
                (_, false) => Ok(Verdict::fail(excerpt(&format!("no browser has {}", listed(&own))))),
            }
        }
        "expressions" => match case.expected.as_str() == Some(gives) {
            true => Ok(Verdict::pass()),
            false => Ok(Verdict::fail(excerpt(&format!(
                "it gives {gives}, and {} in every browser",
                case.expected.as_str().unwrap_or("nothing")
            )))),
        },
        "profiles" => Ok(match (case.expected["gives"] == gives, case.expected["notYet"] == true) {
            (true, false) | (false, true) => Verdict::pass(),
            (true, true) => Verdict::fail("does so by now, and the file says `not yet`"),
            (false, false) => Verdict::fail(excerpt(&format!("gives {gives}"))),
        }),
        _ => {
            let own = Named::deserialize(&case.expected).map_err(|_| unread())?;
            let ours = written(gives).ok_or_else(unread)?;
            let ours = pairs(&ours).map_err(|_| unread())?;
            let ours = ours.into_iter().map(|(path, value)| Ok((below(rest, path)?, value)));
            let ours = ours.collect::<Result<Vec<_>>>().map_err(|_| unread())?;
            let declares =
                answer["declares"].as_array().map(|all| all.iter().filter_map(Value::as_str).collect());
            Ok(compare(&own, &ours, declares.as_ref()))
        }
    }
}

impl Suite for Idl {
    fn name(&self) -> &str {
        "idl"
    }

    fn cases(&self, inputs: &Inputs) -> Result<Vec<Case>> {
        let own = inputs.own();
        let mut all = of_profiles(own)?;
        all.extend(HELD.iter().map(|name| Case {
            id: format!("held/{name}"),
            request: json!({ "held": name }),
            expected: json!(true),
        }));
        for scope in SCOPES {
            let names = names(own, scope)?;
            all.push(Case {
                id: format!("names/{scope}"),
                request: request(own, scope, "JSON.stringify(names)", None)?,
                expected: json!(names.keys().collect::<Vec<_>>()),
            });
            for (name, facts) in &names {
                let expression = format!("JSON.stringify(asked({}))", json!(name));
                all.push(Case {
                    id: format!("{scope}/{name}"),
                    request: request(own, scope, &expression, Some(name))?,
                    expected: serde_json::to_value(facts)?,
                });
            }
        }
        let path = own.join(ANSWERS).join(EXPRESSIONS);
        for one in answers::expressions(&read(&path)?).with_context(|| format!("in {}", path.display()))? {
            let gives = one.gives.with_context(|| format!("no browser was asked for `{}`", one.text))?;
            all.push(Case {
                id: format!("expressions/{}/{}", one.topic, one.number),
                request: request(own, SCOPES[0], &one.text, None)?,
                expected: json!(gives),
            });
        }
        Ok(all)
    }

    /// The program keeps the realm of a global object behind a script (`Run.InterfacesMain`): one takes 8 to 30 s.
    fn begins_with(&self, case: &Case) -> Option<String> {
        let of = |name: &str| case.request[name].as_str();
        Some(format!("{} {}", of("global")?, of("script")?))
    }

    fn judge(&self, case: &Case, answer: &Value) -> Verdict {
        judge(case, answer).unwrap_or_else(|why| why)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const WINDOW: &str = "[A]\n= A wc\n's prototype = Function.prototype\n.length = 0 c  (chromium, firefox)\n.length = 1 c  (webkit)\n.prototype = A.prototype\n.prototype.a = \"a\"/0 wec\n\
        .prototype.b = \"b\"/0 wec  (chromium)\n.prototype.c = \"c\"/0 wec\n.prototype[@@toStringTag] = \"A\" c\n[B] chromium, firefox\n= B wc\n";

    /// The facts of `A` as the browsers have them, but for some that are changed: nothing for a path takes it away.
    fn of(changed: &[(&'static str, &'static str)]) -> Vec<(&'static str, &'static str)> {
        let mut all = vec![
            ("", "A wc"),
            ("'s prototype", "Function.prototype"),
            (".length", "0 c"),
            (".prototype", "A.prototype"),
            (".prototype.a", "\"a\"/0 wec"),
            (".prototype.c", "\"c\"/0 wec"),
            (".prototype[@@toStringTag]", "\"A\" c"),
        ];
        for (path, value) in changed {
            all.retain(|(own, _)| own != path);
            if !value.is_empty() {
                all.push((path, value));
            }
        }
        all
    }

    /// spec 020 FR2: a name is held to what every browser has, and where they differ to one of them; what it lacks counts as another text's only when our IDL doesn't declare it.
    #[test]
    fn a_name_is_held_to_the_browsers() {
        let names = answers::read(WINDOW).unwrap();
        let declares: BTreeSet<&str> = ["a", "c"].into();
        let said = |changed: &[(&'static str, &'static str)], declares: Option<&BTreeSet<&str>>| {
            let verdict = compare(&names["A"], &of(changed), declares);
            format!("{} {}", verdict.status.name(), verdict.why)
        };
        for good in [&[][..], &[(".length", "1 c")], &[(".prototype.b", "\"b\"/0 wec")]] {
            assert_eq!(said(good, Some(&declares)), "pass ", "{good:?}");
        }
        assert_eq!(
            said(&[(".length", "2 c")], Some(&declares)),
            "fail `.length` is 2 c, and 0 c in chromium, firefox, 1 c in webkit"
        );
        assert_eq!(
            said(&[(".prototype.d", "1 e")], Some(&declares)),
            "fail no browser has `.prototype.d`, 1 e"
        );
        assert_eq!(
            said(&[(".prototype.c", "")], Some(&declares)),
            "fail it lacks `.prototype.c`, which every browser has"
        );
        assert_eq!(said(&[(".prototype.c", "")], Some(&["a"].into())), "skip no text here declares `c`");
        // What Web IDL itself gives an object is no text's.
        assert_eq!(
            said(&[(".prototype[@@toStringTag]", "")], None),
            "fail it lacks `.prototype[@@toStringTag]`, which every browser has"
        );
        assert_eq!(
            said(&[(".length", ""), (".prototype.c", "")], Some(&["a"].into())),
            "fail it lacks `.length`, which every browser has"
        );
        // Nothing at all.
        let nothing = |name: &str, declares| compare(&names[name], &[], declares).status;
        assert_eq!(
            [nothing("A", None), nothing("A", Some(&declares)), nothing("B", Some(&declares))],
            [Status::Skip, Status::Fail, Status::Pass]
        );
    }

    /// spec 002 FR7, spec 004 FR4: a test in Lean runs only when somebody asks for its name, so this list has every name that `Run.InterfacesMain` answers for, and no other one. Four of them were written in three commits, and the suite
    /// had never run them.
    #[test]
    fn every_test_in_lean_is_asked_for() {
        let program =
            std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean/Run/InterfacesMain.lean");
        let read =
            |module: &str| std::fs::read_to_string(program.with_file_name(format!("{module}.lean"))).unwrap();
        let main = read("InterfacesMain");
        let joined =
            main.lines().find(|line| line.contains(".lookup name")).expect("the lists joined into one");
        let word = |word| str::trim_start_matches(word, '(').split_once(".all").map(|(module, _)| module);
        let modules: Vec<&str> = joined.split_whitespace().filter_map(word).collect();
        assert_eq!(modules.len(), joined.matches(".all").count(), "{modules:?}");
        let mut written = BTreeSet::new();
        for module in modules {
            // xtask/landing.toml has this test run when one of these files is another one, and knows them by their names.
            assert!(module.ends_with("Test"), "{module}");
            let text = read(module);
            let (_, all) =
                text.split_once("\ndef all : List").unwrap_or_else(|| panic!("{module} has no list"));
            let names: Vec<&str> =
                all.split("(\"").skip(1).map(|rest| rest.split('"').next().unwrap()).collect();
            assert!(!names.is_empty(), "{module}");
            written.extend(names.into_iter().map(str::to_string));
        }
        let asked: BTreeSet<String> = HELD.iter().map(|name| name.to_string()).collect();
        assert_eq!(
            written.difference(&asked).collect::<Vec<_>>(),
            Vec::<&String>::new(),
            "written, and nobody asks for them"
        );
        assert_eq!(
            asked.difference(&written).collect::<Vec<_>>(),
            Vec::<&String>::new(),
            "asked for, and nobody wrote them"
        );
    }

    /// spec 020 FR2, spec 004 FR20: how each kind of case is judged, and that no answer passes for one.
    #[test]
    fn answers_are_judged_by_their_kind() {
        let names = answers::read(WINDOW).unwrap();
        let case = |id: &str, expected: Value| Case { id: id.to_string(), request: Value::Null, expected };
        let status = |case: &Case, answer: Value| Idl.judge(case, &answer).status;
        let of_a = case("window/A", serde_json::to_value(&names["A"]).unwrap());
        let facts: Vec<Value> =
            of(&[]).iter().map(|(path, value)| json!([format!("A{path}"), value])).collect();
        let gives = |value: Value| json!(value.to_string()).to_string();
        assert_eq!(
            status(&of_a, json!({ "gives": gives(json!(facts)), "declares": ["a", "c"] })),
            Status::Pass
        );
        assert_eq!(status(&of_a, json!({ "gives": gives(json!([])), "declares": null })), Status::Skip);
        assert_eq!(
            status(&of_a, json!({ "gives": gives(json!([["B", "1"]])), "declares": [] })),
            Status::Crash
        );
        assert_eq!(status(&of_a, json!({ "stopped": "stuck" })), Status::Crash);
        let of_names = case("names/window", json!(["A", "B"]));
        assert_eq!(status(&of_names, json!({ "gives": gives(json!(["A"])) })), Status::Pass);
        assert_eq!(status(&of_names, json!({ "gives": gives(json!(["A", "C"])) })), Status::Fail);
        assert_eq!(status(&of_names, json!({ "gives": gives(json!([])) })), Status::Crash);
        let expression = case("expressions/calls/1", json!("throws TypeError"));
        // What has to be so of a realm: only a yes is one.
        let held = case("held/equal_nodes", json!(true));
        assert_eq!(
            [json!({ "holds": true }), json!({ "holds": false }), json!({ "gives": "true" })]
                .map(|answer| status(&held, answer)),
            [Status::Pass, Status::Fail, Status::Crash]
        );
        assert_eq!(
            [
                status(&expression, json!({ "gives": "throws TypeError" })),
                status(&expression, json!({ "gives": "1" })),
                status(&expression, json!({}))
            ],
            [Status::Pass, Status::Fail, Status::Crash]
        );
        for (gives, not_yet, is) in [
            ("1", false, Status::Pass),
            ("2", true, Status::Pass),
            ("1", true, Status::Fail),
            ("2", false, Status::Fail),
        ] {
            assert_eq!(
                status(
                    &case("profiles/x/chromium", json!({ "gives": "1", "notYet": not_yet })),
                    json!({ "gives": gives })
                ),
                is
            );
        }
        assert_eq!(
            [
                member(".prototype.a"),
                member(".a"),
                member(".prototype.length"),
                member(".prototype.prototype"),
                member(".prototype[@@iterator]"),
                member(".prototype.a's prototype")
            ],
            [Some("a"), Some("a"), None, None, None, None]
        );
        assert_eq!(listed(&["a"; 10]), "`a`, `a`, `a`, `a`, `a`, `a`, `a`, `a` and 2 more");
    }
}
