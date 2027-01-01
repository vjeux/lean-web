//! What a text says of a field in an item with its name, below the drawing that has it: `Stream ID:  A variable-length integer …`. The first
//! sentence says what the field is, and stands beside it in Lean, with its name and its place. What an item says behind that, and a first
//! sentence that asks something of somebody, is for the Lean that does it, and nothing here quotes it.

use rfc_text::layouts::Structure;
use rfc_text::phrases::in_one_line;
use rfc_text::sections::Section;
use units::sentences::{Form, Passage};

/// Items that call a field otherwise than its drawing: the text, the name there, and that of the field.
const CALLED: [(&str, &str, &str); 3] = [
    ("rfc9000", "ACK Ranges", "ACK Range"),
    ("rfc9368", "Client-Sent Available Versions", "Available Versions"),
    ("rfc9368", "Server-Sent Available Versions", "Available Versions"),
];

/// The first sentence of an item.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Item {
    pub section: String,
    /// The sections whose drawings have the field.
    of: Vec<String>,
    /// The name of the field.
    field: String,
    pub words: String,
}

impl Item {
    /// Whether it is about the field with one of these names of a drawing in this section.
    pub fn is_about(&self, section: &str, names: [&str; 2]) -> bool {
        self.of.iter().any(|own| own == section) && names.contains(&self.field.as_str())
    }
}

/// The name and the first sentence of a paragraph that is an item, when that sentence binds nobody.
pub fn read(paragraph: &str) -> Option<(&str, String)> {
    let (name, rest) = paragraph.split_once(": ")?;
    let is_name = name.starts_with(|c: char| c.is_ascii_alphanumeric())
        && !name.contains(['.', ',', ';', '"'])
        && name.split(' ').count() <= 7;
    let mut passage = Passage::default();
    passage.push(paragraph, Form::Prose);
    let parts = passage.parts();
    let (_, words) = parts.first()?;
    let mut first = Passage::default();
    first.push(words, Form::Prose);
    (is_name && !rest.is_empty() && first.sentences().is_empty()).then(|| (name, words.to_string()))
}

/// The items of a text about fields that it draws. One that the drawings of its own section do not have is about those of the sections
/// inside of it: `Reserved Bits` stands in 17.2, and the packets that have them in 17.2.2 to 17.2.4.
pub fn of(text: &str, sections: &[Section], structures: &[(String, Vec<Structure>)]) -> Vec<Item> {
    let mut found = Vec::new();
    for section in sections {
        let inside = format!("{}.", section.name);
        for paragraph in &section.paragraphs {
            let (line, _) = in_one_line(std::slice::from_ref(paragraph));
            let Some((name, words)) = read(line.trim()) else { continue };
            let called = CALLED.iter().find(|(of, own, _)| *of == text && *own == name);
            let field = called.map_or(name, |(.., field)| field);
            let has = |own: &Structure| own.fields.iter().any(|one| one.name == field);
            let with = |is_it: &dyn Fn(&str) -> bool| -> Vec<String> {
                let own = structures.iter().filter(|(place, all)| is_it(place) && all.iter().any(has));
                own.map(|(place, _)| place.clone()).collect()
            };
            let here = with(&|place| place == section.name);
            let of = if here.is_empty() { with(&|place| place.starts_with(&inside)) } else { here };
            if !of.is_empty() {
                found.push(Item { section: section.name.clone(), of, field: field.to_string(), words });
            }
        }
    }
    found
}

#[cfg(test)]
mod tests {
    use rfc_text::reading::Reading;

    use super::*;

    /// spec 069 FR1: the first sentence of an item is beside its field, with its name; one that asks something of somebody is not, nor one about
    /// something that no drawing has.
    #[test]
    fn items_say_what_a_field_is() {
        let text = "\n1.  A\n\n   Length:  How many bytes of B there are.  It MUST be 4.\n\n   Kind:  The value MUST be 0.\n\n   Other:  No field.\n\n\
                    1.1.  B\n\n   B {\n     Length (8),\n     Kind (8),\n   }\n\n1.2.  C\n\n   C {\n     Length (8),\n   }\n\n   Length:  That of C.\n\n   It \
                    says: no name.\n";
        let mut reading = Reading::new(text);
        let structures = reading.structures().unwrap();
        let found = of("rfc1", reading.sections(), &structures);
        let shown: Vec<_> = found.iter().map(|own| (own.section.as_str(), own.words.as_str())).collect();
        assert_eq!(shown, [("1", "Length: How many bytes of B there are."), ("1.2", "Length: That of C.")]);
        assert!(found[0].is_about("1.1", ["Length", "Length"]) && !found[1].is_about("1.1", ["Length", "B"]));
    }
}
