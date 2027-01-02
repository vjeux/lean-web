//! The browser that is asked for the answers of examples about GLSL (spec 006 FR17, spec 067 FR4): WebGL 2 of the pinned Chromium, which computes on SwiftShader. `cargo xtask examples khronos-gles --ask` asks it behind the
//! Lean: the answers of the examples are the text's.

use std::path::Path;
use std::time::Duration;

use anyhow::{Context as _, Result, bail};
use browsers::{Browser, Kind, Site};
use conformance::examples::Asks;
use conformance::{Limits, Outcome};
use serde_json::Value;

const PAGE: &str = include_str!("webgl.js");

pub struct WebGl {
    browser: Browser,
    version: String,
}

impl WebGl {
    /// From the directory of the browser, which has the name of its version.
    pub fn of(directory: &Path) -> Result<WebGl> {
        let limits = Limits { steps: 0, time: Duration::from_secs(120), memory: 8_192 };
        let browser = Browser::new(Kind::Chromium, directory, Site::new(PAGE), limits).with_webgpu(directory);
        let version = directory.file_name().and_then(|name| name.to_str()).context("a version in UTF-8")?;
        Ok(WebGl { browser, version: version.to_string() })
    }
}

impl Asks for WebGl {
    fn name(&self) -> &str {
        "chromium"
    }

    fn version(&mut self) -> Result<String> {
        Ok(self.version.clone())
    }

    fn ask(&mut self, request: &Value) -> Result<Option<Value>> {
        match self.browser.ask::<Value>(request)? {
            Outcome::Answer(answer) => Ok((!answer.is_null()).then_some(answer)),
            other => bail!("Chromium gives no answer to {request}: {other:?}"),
        }
    }
}
