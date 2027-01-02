//! The keys of a US keyboard, as the remote protocols want them: what a key is called (`uievents-key`), where it is (`uievents-code`), which number older programs know it by (UI Events §7.3) and what it types.

use anyhow::{Result, bail};

/// A key that a user presses.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Key {
    /// The value of `key`, with Shift where the key is called by what it types with it.
    pub key: String,
    pub code: &'static str,
    pub number: u32,
    /// What it types, and nothing for one that types no character.
    pub text: String,
    /// The value of `location`.
    pub location: u32,
    /// The character that WebDriver has for it (§15.6.2, "Keyboard actions").
    pub character: char,
}

/// The keys that type two characters, without Shift and with it.
const PAIRS: [(&str, &str, u32); 48] = [
    ("aA", "KeyA", 65),
    ("bB", "KeyB", 66),
    ("cC", "KeyC", 67),
    ("dD", "KeyD", 68),
    ("eE", "KeyE", 69),
    ("fF", "KeyF", 70),
    ("gG", "KeyG", 71),
    ("hH", "KeyH", 72),
    ("iI", "KeyI", 73),
    ("jJ", "KeyJ", 74),
    ("kK", "KeyK", 75),
    ("lL", "KeyL", 76),
    ("mM", "KeyM", 77),
    ("nN", "KeyN", 78),
    ("oO", "KeyO", 79),
    ("pP", "KeyP", 80),
    ("qQ", "KeyQ", 81),
    ("rR", "KeyR", 82),
    ("sS", "KeyS", 83),
    ("tT", "KeyT", 84),
    ("uU", "KeyU", 85),
    ("vV", "KeyV", 86),
    ("wW", "KeyW", 87),
    ("xX", "KeyX", 88),
    ("yY", "KeyY", 89),
    ("zZ", "KeyZ", 90),
    ("0)", "Digit0", 48),
    ("1!", "Digit1", 49),
    ("2@", "Digit2", 50),
    ("3#", "Digit3", 51),
    ("4$", "Digit4", 52),
    ("5%", "Digit5", 53),
    ("6^", "Digit6", 54),
    ("7&", "Digit7", 55),
    ("8*", "Digit8", 56),
    ("9(", "Digit9", 57),
    ("  ", "Space", 32),
    ("`~", "Backquote", 192),
    ("-_", "Minus", 189),
    ("=+", "Equal", 187),
    ("[{", "BracketLeft", 219),
    ("]}", "BracketRight", 221),
    ("\\|", "Backslash", 220),
    (";:", "Semicolon", 186),
    ("'\"", "Quote", 222),
    (",<", "Comma", 188),
    (".>", "Period", 190),
    ("/?", "Slash", 191),
];

/// The others: how somebody calls one, its `key`, its `code`, its number, what it types, its `location` and the character of WebDriver.
const NAMED: [(&str, &str, &str, u32, &str, u32, char); 48] = [
    ("Enter", "Enter", "Enter", 13, "\r", 0, '\u{E006}'),
    ("NumpadEnter", "Enter", "NumpadEnter", 13, "\r", 3, '\u{E007}'),
    ("Tab", "Tab", "Tab", 9, "", 0, '\u{E004}'),
    ("Backspace", "Backspace", "Backspace", 8, "", 0, '\u{E003}'),
    ("Delete", "Delete", "Delete", 46, "", 0, '\u{E017}'),
    ("Escape", "Escape", "Escape", 27, "", 0, '\u{E00C}'),
    ("Insert", "Insert", "Insert", 45, "", 0, '\u{E016}'),
    ("Home", "Home", "Home", 36, "", 0, '\u{E011}'),
    ("End", "End", "End", 35, "", 0, '\u{E010}'),
    ("PageUp", "PageUp", "PageUp", 33, "", 0, '\u{E00E}'),
    ("PageDown", "PageDown", "PageDown", 34, "", 0, '\u{E00F}'),
    ("ArrowLeft", "ArrowLeft", "ArrowLeft", 37, "", 0, '\u{E012}'),
    ("ArrowUp", "ArrowUp", "ArrowUp", 38, "", 0, '\u{E013}'),
    ("ArrowRight", "ArrowRight", "ArrowRight", 39, "", 0, '\u{E014}'),
    ("ArrowDown", "ArrowDown", "ArrowDown", 40, "", 0, '\u{E015}'),
    ("Shift", "Shift", "ShiftLeft", 16, "", 1, '\u{E008}'),
    ("ShiftRight", "Shift", "ShiftRight", 16, "", 2, '\u{E050}'),
    ("Control", "Control", "ControlLeft", 17, "", 1, '\u{E009}'),
    ("ControlRight", "Control", "ControlRight", 17, "", 2, '\u{E051}'),
    ("Alt", "Alt", "AltLeft", 18, "", 1, '\u{E00A}'),
    ("AltRight", "Alt", "AltRight", 18, "", 2, '\u{E052}'),
    ("Meta", "Meta", "MetaLeft", 91, "", 1, '\u{E03D}'),
    ("MetaRight", "Meta", "MetaRight", 92, "", 2, '\u{E053}'),
    ("F1", "F1", "F1", 112, "", 0, '\u{E031}'),
    ("F2", "F2", "F2", 113, "", 0, '\u{E032}'),
    ("F3", "F3", "F3", 114, "", 0, '\u{E033}'),
    ("F4", "F4", "F4", 115, "", 0, '\u{E034}'),
    ("F5", "F5", "F5", 116, "", 0, '\u{E035}'),
    ("F6", "F6", "F6", 117, "", 0, '\u{E036}'),
    ("F7", "F7", "F7", 118, "", 0, '\u{E037}'),
    ("F8", "F8", "F8", 119, "", 0, '\u{E038}'),
    ("F9", "F9", "F9", 120, "", 0, '\u{E039}'),
    ("F10", "F10", "F10", 121, "", 0, '\u{E03A}'),
    ("F11", "F11", "F11", 122, "", 0, '\u{E03B}'),
    ("F12", "F12", "F12", 123, "", 0, '\u{E03C}'),
    ("Numpad0", "0", "Numpad0", 96, "0", 3, '\u{E01A}'),
    ("Numpad1", "1", "Numpad1", 97, "1", 3, '\u{E01B}'),
    ("Numpad2", "2", "Numpad2", 98, "2", 3, '\u{E01C}'),
    ("Numpad3", "3", "Numpad3", 99, "3", 3, '\u{E01D}'),
    ("Numpad4", "4", "Numpad4", 100, "4", 3, '\u{E01E}'),
    ("Numpad5", "5", "Numpad5", 101, "5", 3, '\u{E01F}'),
    ("Numpad6", "6", "Numpad6", 102, "6", 3, '\u{E020}'),
    ("Numpad7", "7", "Numpad7", 103, "7", 3, '\u{E021}'),
    ("Numpad8", "8", "Numpad8", 104, "8", 3, '\u{E022}'),
    ("Numpad9", "9", "Numpad9", 105, "9", 3, '\u{E023}'),
    ("NumpadMultiply", "*", "NumpadMultiply", 106, "*", 3, '\u{E024}'),
    ("NumpadAdd", "+", "NumpadAdd", 107, "+", 3, '\u{E025}'),
    ("NumpadSubtract", "-", "NumpadSubtract", 109, "-", 3, '\u{E027}'),
];

/// A key by the character that it types, by its `key`, or by its `code` where several have the same `key`.
pub fn key(name: &str) -> Result<Key> {
    let mut letters = name.chars();
    if let (Some(letter), None) = (letters.next(), letters.next()) {
        let Some((_, code, number)) = PAIRS.iter().find(|(both, ..)| both.contains(letter)) else {
            bail!("no key of a US keyboard types `{name}`")
        };
        return Ok(Key {
            key: name.into(),
            code,
            number: *number,
            text: name.into(),
            location: 0,
            character: letter,
        });
    }
    let Some((_, key, code, number, text, location, character)) = NAMED.iter().find(|(own, ..)| *own == name)
    else {
        bail!("no key is called `{name}`")
    };
    Ok(Key {
        key: key.to_string(),
        code,
        number: *number,
        text: text.to_string(),
        location: *location,
        character: *character,
    })
}

/// The modifiers, each as a bit of what Chromium and WebKit are told about the mouse: Alt, Control, Meta, Shift. 0 for a key that is none.
pub fn bit(key: &Key) -> u32 {
    match key.key.as_str() {
        "Alt" => 1,
        "Control" => 2,
        "Meta" => 4,
        "Shift" => 8,
        _ => 0,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR6: each key is found by what somebody calls it, and no two are at the same place.
    #[test]
    fn keys_are_found_by_their_names() {
        let a = key("a").unwrap();
        assert_eq!((a.key.as_str(), a.code, a.number, a.text.as_str(), bit(&a)), ("a", "KeyA", 65, "a", 0));
        let percent = key("%").unwrap();
        assert_eq!((percent.key.as_str(), percent.code, percent.number), ("%", "Digit5", 53));
        let shift = key("ShiftRight").unwrap();
        assert_eq!((shift.key.as_str(), shift.location, bit(&shift)), ("Shift", 2, 8));
        assert!(key("é").is_err() && key("Hyper").is_err() && key("").is_err());
        let mut places: Vec<&str> = PAIRS
            .iter()
            .map(|(_, code, _)| *code)
            .chain(NAMED.iter().map(|(_, _, code, ..)| *code))
            .collect();
        places.sort_unstable();
        places.dedup();
        assert_eq!(places.len(), PAIRS.len() + NAMED.len());
    }
}
