//! How the database's names, values and lines are written in Lean (spec 061 FR16).

use anyhow::{Result, ensure};

use crate::data::{Conditional, Data, Kind, Property, Value};

/// The properties whose rules have the short names of the values: UAX #9, #11, #14 and #44.
const SHORT: &[&str] = &["gc", "bc", "ea", "lb"];
/// The mappings whose default is no value, and not the code point.
pub const NONE: &[&str] = &["bmg", "bpb", "EqUIdeo"];

/// `Line_Break` as a name of a type, `LineBreak`, and `NFKC_Casefold` as `NfkcCasefold`.
pub fn type_name(long: &str) -> String {
    let words = long.split('_').map(|word| {
        let is_capital = word.chars().all(|c| !c.is_ascii_lowercase());
        let rest = word.chars().skip(1).map(move |c| if is_capital { c.to_ascii_lowercase() } else { c });
        word.chars().take(1).flat_map(char::to_uppercase).chain(rest).collect::<String>()
    });
    words.collect()
}

/// `LineBreak` as a name of a function, `lineBreak`.
pub fn function(name: &str) -> String {
    name.chars().take(1).flat_map(char::to_lowercase).chain(name.chars().skip(1)).collect()
}

/// The type that the values of a property have. The four quick checks have one.
pub fn value_type(property: &Property) -> String {
    if property.long.ends_with("_Quick_Check") { "QuickCheck".to_string() } else { type_name(&property.long) }
}

/// The values of the type of a property that it has in no version itself.
pub fn others(versions: &[Data], property: &Property) -> Result<Vec<Value>> {
    if property.kind != Kind::Named {
        return Ok(Vec::new());
    }
    let mut all = values_of(versions, &value_type(property))?;
    let own = |value: &Value| {
        versions.iter().any(|version| version.values[&property.short].iter().any(|of| of.long == value.long))
    };
    all.retain(|value| !own(value));
    Ok(all)
}

/// The values of a type in all versions, the newest one's first: those of each property that has it.
pub fn values_of(versions: &[Data], kind: &str) -> Result<Vec<Value>> {
    let mut all: Vec<Value> = Vec::new();
    for version in versions.iter().rev() {
        let of_type = version.properties.iter().filter(|p| p.kind == Kind::Named && value_type(p) == kind);
        for value in of_type.flat_map(|property| &version.values[&property.short]) {
            match all.iter().find(|known| known.long == value.long) {
                None => all.push(value.clone()),
                Some(known) => ensure!(known.names == value.names, "{kind}: {} has other names", value.long),
            }
        }
    }
    Ok(all)
}

/// How a value of a property is called in Lean.
pub fn constructor<'a>(property: &str, value: &'a Value) -> &'a str {
    if SHORT.contains(&property) { &value.short } else { &value.long }
}

/// The type of a property's values, with all of their names. The groups of General_Category are values that no code point has.
pub fn enumeration(property: &Property, kind: &str, values: &[Value]) -> Result<String> {
    let groups: Vec<&Value> = values.iter().filter(|value| !value.parts.is_empty()).collect();
    ensure!(groups.is_empty() || property.short == "gc", "{} has groups", property.long);
    let own = |value: &Value| constructor(&property.short, value).to_string();
    let constructors: String = values.iter().map(|value| format!("  | {}\n", own(value))).collect();
    let names = values.iter().map(|value| format!("(.{}, [{}])", own(value), quoted(&value.names)));
    let about = if kind == "QuickCheck" { "the four quick checks" } else { &property.long };
    let mut out = format!(
        "/-- The values of {about}. -/\ninductive {kind} where\n{constructors}deriving Repr, DecidableEq, Inhabited\n\n\
         instance : Named {kind} := ⟨{}⟩\n\n",
        lines(names, 2)
    );
    if !groups.is_empty() {
        let groups = groups.iter().map(|group| {
            let parts: Vec<String> = group.parts.iter().map(|part| format!(".{part}")).collect();
            format!("(.{}, [{}])", own(group), parts.join(", "))
        });
        out.push_str(&format!(
            "/-- The values that stand for several others, which no code point has. -/\n\
             def {kind}.groups : List ({kind} × List {kind}) := {}\n\n",
            lines(groups, 2)
        ));
    }
    Ok(out)
}

/// The names of the combining classes, which are numbers: the values of a type that is none.
pub fn combining_classes(values: &[Value]) -> String {
    let named = values.iter().map(|value| format!("({}, [{}])", value.names[0], quoted(&value.names)));
    format!(
        "/-- The names of the values of Canonical_Combining_Class, which are numbers. -/\n\
         def combiningClasses : List (Nat × List String) := {}\n\n",
        lines(named, 2)
    )
}

/// A property as `Unicode.Property`: its names, and the function that gives its values. `others` are values of the same type that it
/// has in no version: NFD_Quick_Check is never `Maybe`.
pub fn as_value(property: &Property, others: &[Value]) -> String {
    let Property { short, long, kind, .. } = property;
    let own = function(&type_name(long));
    let (of, given) = match kind {
        Kind::Named if short == "ccc" => ("ofNumbered", format!("combiningClasses (·.{own})")),
        Kind::Named => {
            let others: Vec<String> = others.iter().map(|value| format!(".{}", value.long)).collect();
            let without = format!(" (without := [{}])", others.join(", "));
            let without = if others.is_empty() { "" } else { &without };
            ("ofNamed", format!("{}.ctorIdx (·.{own}){without}", value_type(property)))
        }
        Kind::Binary => ("ofBinary", format!("(·.is{})", type_name(long))),
        Kind::Numeric => ("ofNumber", format!("(·.{own})")),
        Kind::Scripts => ("ofScripts", format!("(·.{own})")),
        Kind::Mapping if NONE.contains(&&short[..]) => ("ofPairs", format!("(·.{own})")),
        Kind::Mapping => ("ofMapping", format!("(·.{own})")),
    };
    format!(".{of} [{}] {given}", quoted(&property.names))
}

/// A line of `SpecialCasing.txt`: a condition is a context, or else the short name of a language.
pub fn special(case: &Conditional) -> String {
    let context = |name: &str| match name {
        "Final_Sigma" => Some(".finalSigma"),
        "After_Soft_Dotted" => Some(".afterSoftDotted"),
        "More_Above" => Some(".moreAbove"),
        "Not_Before_Dot" => Some(".notBeforeDot"),
        "After_I" => Some(".afterI"),
        _ => None,
    };
    let option = |found: Option<String>| found.map_or("none".to_string(), |text| format!("some {text}"));
    let own = case.conditions.iter().find_map(|name| context(name)).map(str::to_string);
    let language =
        case.conditions.iter().find(|name| context(name).is_none()).map(|name| format!("{name:?}"));
    let Conditional { point, lower, title, upper, .. } = case;
    let (lower, title, upper) = (list(lower), list(title), list(upper));
    format!("⟨{point:#x}, {lower}, {title}, {upper}, {}, {}⟩", option(language), option(own))
}

fn quoted(names: &[String]) -> String {
    names.iter().map(|name| format!("{name:?}")).collect::<Vec<_>>().join(", ")
}

/// Code points as a list.
pub fn list(points: &[u32]) -> String {
    format!("[{}]", points.iter().map(|c| format!("{c:#x}")).collect::<Vec<_>>().join(", "))
}

/// A list with a line for each item.
pub fn lines(items: impl IntoIterator<Item = String>, indent: usize) -> String {
    let space = " ".repeat(indent);
    let items: Vec<String> = items.into_iter().collect();
    if items.is_empty() {
        "[]".to_string()
    } else {
        format!("[\n{space}{}]", items.join(&format!(",\n{space}")))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 061 FR16: the names of types and functions, from those of the properties.
    #[test]
    fn names_are_those_of_lean() {
        let names = ["Line_Break", "NFKC_Casefold", "IDS_Binary_Operator", "Age"].map(type_name);
        assert_eq!(names, ["LineBreak", "NfkcCasefold", "IdsBinaryOperator", "Age"]);
        assert_eq!(
            names.map(|name| function(&name)),
            ["lineBreak", "nfkcCasefold", "idsBinaryOperator", "age"]
        );
    }

    /// spec 061 FR8: the conditions of `SpecialCasing.txt`, a language, a context or both.
    #[test]
    fn conditions_are_a_language_and_a_context() {
        let own = |conditions: &[&str]| {
            let conditions = conditions.iter().map(ToString::to_string).collect();
            special(&Conditional {
                point: 0x49,
                lower: vec![0x131],
                title: vec![],
                upper: vec![],
                conditions,
            })
        };
        assert_eq!(own(&["Final_Sigma"]), "⟨0x49, [0x131], [], [], none, some .finalSigma⟩");
        assert_eq!(own(&["tr", "After_I"]), "⟨0x49, [0x131], [], [], some \"tr\", some .afterI⟩");
        assert_eq!(own(&["az"]), "⟨0x49, [0x131], [], [], some \"az\", none⟩");
    }
}
