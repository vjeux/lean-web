//! Classes of the syntax description language as Lean (spec 066 FR5): the classes here are made up, for the words of the texts may not be in the repository.

#![forbid(unsafe_code)]

use boxes::lean::{Placed, definitions};
use boxes::parse::read;

/// The Lean of a piece, a line for each member of a body.
fn lean(source: &str) -> Vec<String> {
    let items = read(source).unwrap_or_else(|why| panic!("{why:#}\n{source}"));
    let placed: Vec<Placed> =
        items.into_iter().map(|item| Placed { place: "1.2".to_string(), item }).collect();
    let all = definitions(&placed).unwrap_or_else(|why| panic!("{why:#}\n{source}"));
    all.lines().map(|line| line.trim_end_matches([',', ']']).to_string()).collect()
}

fn why(source: &str) -> String {
    let items = match read(source) {
        Ok(items) => items,
        Err(why) => return format!("{why:#}"),
    };
    let placed: Vec<Placed> =
        items.into_iter().map(|item| Placed { place: "1.2".to_string(), item }).collect();
    format!("{:#}", definitions(&placed).expect_err("it is no Lean"))
}

#[track_caller]
fn has(source: &str, lines: &[&str]) {
    let all = lean(source);
    for line in lines {
        assert!(all.iter().any(|own| own.trim() == *line), "`{line}` is not in\n{}", all.join("\n"));
    }
}

/// spec 066 FR5: fields with their widths and values, an array to the end, a template, whose value only a writer needs, and one that need not be there.
#[test]
fn fields_have_their_widths_and_values() {
    has(
        "aligned(8) class LidBox extends FullBox('lidd', version = 1, 0) {\n  unsigned int(4) height;\n  signed int(2*8) offset = 3;\n  template unsigned int(8) color = 5;\n  const bit(3) kind = 0b101;\n  \
         unsigned int(8) data[];\n  utf8string label; // optional\n}",
        &[
            "parent := some ⟨\"FullBox\", [(none, (.code \"lidd\")), (some \"version\", (.number 1)), (none, (.number 0))]⟩",
            ".field { kind := (.unsigned (.number 4)), name := \"height\" }",
            ".field { kind := (.signed (.two .times (.number 2) (.number 8))), name := \"offset\", value := some (.number 3) }",
            ".field { kind := (.unsigned (.number 8)), name := \"color\" }",
            ".field { kind := (.unsigned (.number 3)), name := \"kind\", value := some (.number 5) }",
            ".field { kind := (.unsigned (.number 8)), name := \"data\", size := some none }",
            ".field { kind := (.text \"utf8string\"), name := \"label\", isOptional := true }",
        ],
    );
}

/// spec 066 FR5: a class that is called `struct`, one of which another one has as many as a number says that no bits stand for.
#[test]
fn structs_are_classes() {
    assert!(
        boxes::parse::has_class("struct Lid { int(8) size; }") && !boxes::parse::has_class("struct = { 2 }")
    );
    has(
        "struct Lid {\n  int(8) size;\n}\naligned(8) class Pot {\n  unsigned int(1) has_two;\n  int count = (has_two)*1 + 1;\n  Lid lids[count];\n}",
        &[
            "def Lid : Class where",
            ".field { kind := (.signed (.number 8)), name := \"size\" }",
            ".set \"count\" (.two .plus (.two .times (.name \"has_two\") (.number 1)) (.number 1))",
            ".field { kind := (.class_ ⟨\"Lid\", []⟩), name := \"lids\", size := some (some (.name \"count\")) }",
        ],
    );
}

/// spec 066 FR5: loops, conditions with and without braces, a field of a record in an expression, a number that no bits stand for, and one of a list by its place.
#[test]
fn members_go_into_each_other() {
    has(
        "class Lids(int version) {\n  int size = (version + 1) * 16;\n  for (i=0; i < count; i++) {\n    unsigned int(size) lid[[i]];\n    if (version == 1 && !is_small) unsigned int(8) more; else unsigned int(4) less;\n  }\n}",
        &[
            "parameters := [\"version\"",
            ".set \"size\" (.two .times (.two .plus (.name \"version\") (.number 1)) (.number 16))",
            ".for_ \"i\" (some (.number 0)) (some (.two .less (.name \"i\") (.name \"count\"))) (some (.two .plus (.name \"i\") (.number 1))) [",
            ".field { kind := (.unsigned (.name \"size\")), name := \"lid\", place := some (.name \"i\") }",
            ".if_ (.two .and (.two .equal (.name \"version\") (.number 1)) (.not (.name \"is_small\"))) [",
        ],
    );
}

/// spec 066 FR5: padding is a field of its own, and a name for bytes that stand elsewhere is none, with what is assigned to it.
#[test]
fn names_without_bits_are_left_out() {
    let source = "class Lids {\n  unsigned int(3) count;\n  trailing_bits();\n  unsigned int(8) lids[]; // non-parsed variable\n  if (count > 0) {\n    unsigned int(8) own[count];\n    lids = own;\n  }\n}";
    has(
        source,
        &[
            ".field { kind := .padding, name := \"trailing_bits\" }",
            ".field { kind := (.unsigned (.number 8)), name := \"own\", size := some (some (.name \"count\")) }] [",
        ],
    );
    assert!(
        !lean(source)
            .iter()
            .any(|line| line.contains("\"lids\"") && line.contains(".field") || line.contains(".set"))
    );
}

/// spec 066 FR5: two classes of one name are told by the type of their box, and each name of a field stands behind its class.
#[test]
fn definitions_have_names() {
    let all = lean(
        "class LidBox extends Box('lid1') { unsigned int(8) end; }\nclass LidBox extends Box('lid2') { LidBox inner; }",
    );
    for name in ["def LidBox_lid1 : Class where", "def LidBox_lid2 : Class where", "/-- 1.2 -/"] {
        assert!(all.iter().any(|line| line == name), "{name}: {all:?}");
    }
    assert!(
        all.iter()
            .any(|line| line.starts_with("def LidBox_lid1.") && line.ends_with("Name Nat := ⟨\"end\"⟩")),
        "{all:?}"
    );
}

/// spec 066 FR5: a number that one version of a class has with a sign is an integer in all of them, whichever comes first, and one that has none anywhere is a natural number.
#[test]
fn numbers_have_a_sign_in_every_version() {
    let all = lean(
        "class Lids(version) {\n  if (version == 1) { unsigned int(5) lid; unsigned int(6) shade; signed int(7) place; }\n  else { signed int(5) lid; unsigned int(6) shade; unsigned int(7) place; }\n}",
    );
    for (name, of) in [("lid", "Int"), ("shade", "Nat"), ("place", "Int")] {
        let line = format!("Name {of} := ⟨\"{name}\"⟩");
        assert_eq!(all.iter().filter(|own| own.contains(&line)).count(), 1, "{line}: {all:?}");
    }
}

/// spec 066 FR5: what is no class is refused, with its line or its name.
#[test]
fn what_cannot_be_read_is_refused() {
    for (source, says) in [
        ("class Lids {\n  unsigned int(8) lid\n}", "line 3"),
        ("class Lids {\n  unsigned int(8) lid;\n", "class Lids: the piece ends too early"),
        ("class Lids { unsigned int(8 lid; }", "line 1"),
        ("class A { unsigned int(8) a; }\nclass A { unsigned int(8) a; }", "`A` is there twice"),
    ] {
        let why = why(source);
        assert!(why.contains(says), "{source}: {why}");
    }
}
