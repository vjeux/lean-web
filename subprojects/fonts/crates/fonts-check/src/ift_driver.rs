#![forbid(unsafe_code)]
//! What fontations' `incremental-font-transfer` makes of incremental fonts (spec 064 FR25): Chromium extends fonts with this library (`ift_patcher.rs` of its
//! platform code), and calls it as this program does. A line of JSON for each line; `ift.rs` compiles it with the crates that Chromium has.
//!
//! `{"font": "<digits>", "patches": [["<address>", "<digits>"], …], "characters": [65, …], "features": ["smcp", …], "space": [["wght", 26214400, 45875200], …]}`, with
//! the ends of an axis in 1/65536: `{"applied": […], "font": "<digits>"}` with the addresses that were asked for, or also `failed`, and why.

use std::collections::HashMap;
use std::io::{BufRead as _, Write as _};

use incremental_font_transfer::font_patch::PatchingError;
use incremental_font_transfer::patch_group::{PatchGroup, UrlStatus};
use incremental_font_transfer::patchmap::{DesignSpace, PatchUrl, SubsetDefinition};
use read_fonts::FontRef;
use read_fonts::types::{Fixed, Tag};

/// The limits of Chromium, which are the text's (§4.3, step 9).
const MOST_INVALIDATING: usize = 100;
const MOST: usize = 2000;

/// The words of a line between marks of JSON: numbers, and what stands in quotes, which has no escapes here.
struct Line<'a> {
    rest: &'a str,
}

impl<'a> Line<'a> {
    /// What comes behind a key.
    fn at(line: &'a str, key: &str) -> Line<'a> {
        let from = line.find(&format!("\"{key}\":")).expect("a line with this key") + key.len() + 3;
        Line { rest: &line[from..] }
    }

    fn text(&mut self) -> &'a str {
        let from = self.rest.find('"').expect("a text") + 1;
        let to = from + self.rest[from..].find('"').expect("the end of a text");
        let text = &self.rest[from..to];
        self.rest = &self.rest[to + 1..];
        text
    }

    /// The next list of texts and numbers, each as it stands, up to its end.
    fn list(&mut self) -> Vec<&'a str> {
        let from = self.rest.find('[').expect("a list") + 1;
        let to = from + self.rest[from..].find(']').expect("the end of a list");
        let list = &self.rest[from..to];
        self.rest = &self.rest[to + 1..];
        list.split(',').map(|word| word.trim().trim_matches('"')).filter(|word| !word.is_empty()).collect()
    }

    /// The lists in a list.
    fn lists(&mut self) -> Vec<Vec<&'a str>> {
        let from = self.rest.find('[').expect("a list") + 1;
        self.rest = &self.rest[from..];
        let mut all = Vec::new();
        loop {
            match self.rest.trim_start_matches([',', ' ']).chars().next() {
                Some('[') => all.push(self.list()),
                _ => return all,
            }
        }
    }
}

fn bytes(digits: &str) -> Vec<u8> {
    let pair = |i: usize| u8::from_str_radix(&digits[i..i + 2], 16).expect("hexadecimal digits");
    (0..digits.len()).step_by(2).map(pair).collect()
}

fn digits(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

fn number<T: std::str::FromStr>(word: &str) -> T {
    word.parse().ok().expect("a number")
}

fn tag(word: &str) -> Tag {
    Tag::new_checked(word.as_bytes()).expect("a tag")
}

fn wanted(line: &str) -> SubsetDefinition {
    let mut wanted = SubsetDefinition::default();
    for word in Line::at(line, "characters").list() {
        wanted.codepoints.insert(number(word));
    }
    for word in Line::at(line, "features").list() {
        wanted.feature_tags.insert(tag(word));
    }
    if let DesignSpace::Ranges(ranges) = &mut wanted.design_space {
        for part in Line::at(line, "space").lists() {
            let end = |k: usize| Fixed::from_bits(number(part[k]));
            ranges.entry(tag(part[0])).or_default().insert(end(1)..=end(2));
        }
    }
    wanted
}

/// A font on its way to all that is wanted.
struct Extension<'a> {
    font: Vec<u8>,
    patches: &'a HashMap<&'a str, Vec<u8>>,
    loaded: HashMap<PatchUrl, UrlStatus>,
    /// The addresses that were asked for, in their order.
    asked: Vec<String>,
    invalidating: usize,
}

impl Extension<'_> {
    /// Chromium's `BeginFetching`: ask for all patches that can be applied together and are not there, of which one that can't be loaded ends everything. Whether there was any.
    fn load(&mut self, wanted: &SubsetDefinition) -> Result<bool, String> {
        let own = FontRef::new(&self.font).map_err(|why| why.to_string())?;
        let next = PatchGroup::select_next_patches(own, &self.loaded, wanted).map_err(|why| why.to_string())?;
        let before = self.asked.len();
        for url in next.urls() {
            if self.loaded.contains_key(url) {
                continue;
            }
            self.asked.push(url.as_ref().to_string());
            let patch = self.patches.get(url.as_ref()).ok_or("a patch that is not there")?;
            self.loaded.insert(url.clone(), UrlStatus::Pending(patch.clone()));
        }
        if self.asked.len() > MOST { Err("too many patches".to_string()) } else { Ok(self.asked.len() > before) }
    }

    /// Its `ApplyPatches`: apply what is there, until another patch is needed or none is left.
    fn apply(&mut self, wanted: &SubsetDefinition) -> Result<(), String> {
        loop {
            let own = FontRef::new(&self.font).map_err(|why| why.to_string())?;
            let next = PatchGroup::select_next_patches(own, &self.loaded, wanted).map_err(|why| why.to_string())?;
            let is_pending = |url: &str| matches!(self.loaded.get(&PatchUrl::new(url)), Some(UrlStatus::Pending(_)));
            self.invalidating += usize::from(next.next_invalidating_patch().is_some_and(|patch| is_pending(patch.url())));
            if self.invalidating > MOST_INVALIDATING {
                return Err("too many patches".to_string());
            }
            match next.apply_next_patches(&mut self.loaded) {
                Ok(font) => self.font = font,
                Err(PatchingError::EmptyPatchList | PatchingError::MissingPatches) => return Ok(()),
                Err(why) => return Err(why.to_string()),
            }
        }
    }

    /// All of it, or why it stops.
    fn run(&mut self, wanted: &SubsetDefinition) -> Result<(), String> {
        while self.load(wanted)? {
            self.apply(wanted)?;
        }
        Ok(())
    }
}

fn main() {
    let mut out = std::io::stdout().lock();
    for line in std::io::stdin().lock().lines() {
        let line = line.expect("a line");
        let own = Line::at(&line, "patches").lists();
        let patches: HashMap<&str, Vec<u8>> = own.iter().map(|patch| (patch[0], bytes(patch[1]))).collect();
        let font = bytes(Line::at(&line, "font").text());
        let mut own = Extension { font, patches: &patches, loaded: HashMap::new(), asked: Vec::new(), invalidating: 0 };
        let failed = match own.run(&wanted(&line)) {
            Ok(()) => String::new(),
            Err(why) => format!(", \"failed\": \"{}\"", why.replace(['"', '\\', '\n'], "'")),
        };
        let asked = own.asked.iter().map(|url| format!("\"{url}\"")).collect::<Vec<_>>().join(", ");
        writeln!(out, "{{\"applied\": [{asked}], \"font\": \"{}\"{failed}}}", digits(&own.font)).expect("somebody reads");
        out.flush().expect("somebody reads");
    }
}
