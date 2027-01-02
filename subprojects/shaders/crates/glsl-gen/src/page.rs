//! The lines of a text by its sections.

use std::path::Path;

use anyhow::{Context as _, Result};
use pdf_text::{Document, Names};

/// A piece of a line, and how far from the left edge of the page it begins and ends.
#[derive(Clone, Debug, PartialEq)]
pub struct Cell {
    pub left: f64,
    pub right: f64,
    pub text: String,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Line {
    pub page: usize,
    pub cells: Vec<Cell>,
    pub is_bold: bool,
    pub is_italic: bool,
    pub is_fixed: bool,
}

impl Line {
    pub fn left(&self) -> f64 {
        self.cells.first().map_or(0.0, |cell| cell.left)
    }

    pub fn text(&self) -> String {
        self.cells.iter().map(|cell| cell.text.as_str()).collect::<Vec<_>>().join(" ")
    }
}

/// The sections of a text, each with its lines.
pub struct Page {
    sections: Vec<(String, Vec<Line>)>,
}

impl Page {
    pub fn read(path: &Path, names: &Names) -> Result<Page> {
        let bytes = std::fs::read(path)?;
        let document = Document::read(bytes, names)?;
        let line = |placed: &pdf_text::document::Placed| Line {
            page: placed.page,
            cells: placed
                .line
                .cells
                .iter()
                .map(|cell| Cell { left: cell.left, right: cell.right, text: cell.text.clone() })
                .collect(),
            is_bold: placed.line.is_bold,
            is_italic: placed.line.is_italic,
            is_fixed: placed.line.is_fixed,
        };
        let lines = |section: &pdf_text::document::Section| {
            section.blocks.iter().flat_map(|block| &block.lines).map(line).collect()
        };
        Ok(Page { sections: document.sections.iter().map(|one| (one.name.clone(), lines(one))).collect() })
    }

    pub fn section(&self, name: &str) -> Result<&[Line]> {
        let found = self.sections.iter().find(|(own, _)| own == name);
        found.map(|(_, lines)| lines.as_slice()).with_context(|| format!("no section {name}"))
    }

    /// All sections by their names.
    pub fn all(&self) -> impl Iterator<Item = (&str, &[Line])> {
        self.sections.iter().map(|(name, lines)| (name.as_str(), lines.as_slice()))
    }

    /// The sections of a chapter by their names, without what stands in the chapter itself.
    pub fn under(&self, chapter: &str) -> impl Iterator<Item = (&str, &[Line])> {
        let start = format!("{chapter}.");
        let own = self.sections.iter().filter(move |(name, _)| name.starts_with(&start));
        own.map(|(name, lines)| (name.as_str(), lines.as_slice()))
    }
}
