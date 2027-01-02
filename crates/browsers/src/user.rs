//! What a user does with a browser: keys, the mouse, fingers and an input method, each as the browser's own remote protocol does it, so that its events are those of a real one (spec 004 FR6).
//!
//! Chromium is spoken to by the DevTools protocol, Firefox by WebDriver BiDi and by Marionette, which has the input method, and WebKit by the pipe of Playwright's build. Whoever asks says only what
//! the user does, as a list of acts:
//!
//! - `["down", "a"]`, `["repeat", "a"]` while it is held, `["up", "a"]`: a key of a US keyboard by its `key`, or by its `code` where there are two (`crate::keyboard`);
//! - `["move", x, y]`, `["press", button]`, `["release", button]`, `["wheel", dx, dy]`: the mouse, in the viewport of the page;
//! - `["touch", "start" | "move" | "end" | "cancel", [[id, x, y], …]]`: fingers on the screen;
//! - `["compose", text, caret]`, `["commit", text]`: an input method. WebKit's build has no way for one.

use std::fs::File;
use std::io::{BufRead as _, BufReader, Read as _, Write as _};
use std::net::{Ipv4Addr, TcpStream};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result, bail, ensure};
use serde_json::{Value, json};

use crate::keyboard::{self, Key};
use crate::socket::{PATIENCE, Socket};
use crate::start::Kind;

/// The buttons of a mouse by their numbers, as Chromium and WebKit call them, and their bits in `buttons` (Pointer Events §3.1.1).
const BUTTONS: [(&str, u32); 5] = [("left", 1), ("middle", 4), ("right", 2), ("back", 8), ("forward", 16)];

/// How long after a press the next one at the same place makes a double click.
const AGAIN: Duration = Duration::from_millis(400);

/// The place of a window that has the focus of the system, which a page needs for its own (HTML §6.6.3): each browser here has no screen.
const SIZE: (u32, u32) = (800, 600);

/// Where WebKit's build reads commands, and where it writes what it says.
pub const PIPES: [&str; 2] = ["in", "out"];

/// Marionette's greeting, its commands and its answers: `<length>:<JSON>`.
struct Marionette {
    to: TcpStream,
    from: BufReader<TcpStream>,
}

/// How a browser is spoken to.
enum Remote {
    /// With the session of the page.
    Chromium { socket: Socket, session: String },
    /// With the browsing context of the page.
    Firefox { socket: Socket, context: String, marionette: Marionette },
    /// With the page.
    Webkit { to: File, from: BufReader<File>, page: String },
}

/// A user with a browser: what is down of the keyboard and the mouse.
pub struct User {
    remote: Remote,
    /// The number of the last command.
    last: u64,
    modifiers: u32,
    buttons: u32,
    place: (i64, i64),
    /// How many clicks at this place the next press belongs to, and when and where the last one was.
    clicks: u32,
    pressed: Option<(Instant, (i64, i64))>,
}

/// Ask until something is there.
fn wait<T>(what: &str, mut look: impl FnMut() -> Option<T>) -> Result<T> {
    let until = Instant::now() + PATIENCE;
    while Instant::now() < until {
        if let Some(found) = look() {
            return Ok(found);
        }
        std::thread::sleep(Duration::from_millis(50));
    }
    bail!("{what} did not come in {} s", PATIENCE.as_secs())
}

/// The modifiers as WebKit has them for a key, which is another order than for its mouse: Shift, Control, Alt, Meta.
fn for_keys_of_webkit(modifiers: u32) -> u32 {
    (modifiers >> 3 & 1) | (modifiers & 2) | (modifiers & 1) << 2 | (modifiers >> 2 & 1) << 3
}

impl Marionette {
    fn open(port: u16) -> Result<Marionette> {
        let to = TcpStream::connect((Ipv4Addr::LOCALHOST, port)).context("opening Marionette")?;
        to.set_read_timeout(Some(PATIENCE))?;
        let mut own = Marionette { from: BufReader::new(to.try_clone()?), to };
        // It greets first.
        own.read()?;
        Ok(own)
    }

    fn read(&mut self) -> Result<Value> {
        let mut length = Vec::new();
        self.from.read_until(b':', &mut length)?;
        ensure!(length.pop().is_some(), "Marionette has closed the connection");
        let mut body = vec![0; String::from_utf8(length)?.parse()?];
        self.from.read_exact(&mut body)?;
        Ok(serde_json::from_slice(&body)?)
    }

    fn call(&mut self, last: &mut u64, name: &str, params: &Value) -> Result<Value> {
        *last += 1;
        let text = json!([0, *last, name, params]).to_string();
        write!(self.to, "{}:{text}", text.len())?;
        loop {
            let answer = self.read()?;
            if answer[1] == *last {
                ensure!(answer[2].is_null(), "{name}: {}", answer[2]);
                return Ok(answer[3].clone());
            }
        }
    }
}

impl Remote {
    fn call(&mut self, last: &mut u64, method: &str, params: Value) -> Result<Value> {
        *last += 1;
        let mut said = json!({ "id": *last, "method": method, "params": params });
        match self {
            Remote::Chromium { socket, session } => {
                if !session.is_empty() {
                    said["sessionId"] = json!(session);
                }
                socket.send(&said.to_string())?;
            }
            Remote::Firefox { socket, .. } => socket.send(&said.to_string())?,
            Remote::Webkit { to, page, .. } => {
                if !page.is_empty() {
                    said["pageProxyId"] = json!(page);
                }
                to.write_all(format!("{said}\0").as_bytes())?;
            }
        }
        loop {
            let text = match self {
                Remote::Chromium { socket, .. } | Remote::Firefox { socket, .. } => socket.receive()?,
                Remote::Webkit { from, .. } => {
                    let mut all = Vec::new();
                    from.read_until(0, &mut all)?;
                    ensure!(all.pop().is_some(), "WebKit has closed its pipe");
                    String::from_utf8(all)?
                }
            };
            let answer: Value = serde_json::from_str(&text).with_context(|| format!("no JSON: {text}"))?;
            if answer["id"] == *last {
                ensure!(answer["error"].is_null(), "{method}: {answer}");
                return Ok(answer["result"].clone());
            }
        }
    }
}

/// The address of the page that is open, by the list of a browser.
fn is_ours(one: &Value) -> bool {
    one["url"].as_str().is_some_and(|url| url.starts_with("http://127.0.0.1"))
}

impl User {
    /// Somebody in front of a browser that `Kind::command` has started with a remote protocol, with this page before them.
    pub fn of(kind: Kind, profile: &Path, address: &str) -> Result<User> {
        let mut last = 0;
        let remote = match kind {
            Kind::Chromium => chromium(profile, &mut last)?,
            Kind::Firefox => firefox(profile, &mut last)?,
            Kind::Webkit => webkit(profile, address, &mut last)?,
        };
        Ok(User { remote, last, modifiers: 0, buttons: 0, place: (0, 0), clicks: 0, pressed: None })
    }

    fn call(&mut self, method: &str, params: Value) -> Result<()> {
        self.remote.call(&mut self.last, method, params).map(drop)
    }

    /// An action of WebDriver (§15), for Firefox.
    fn perform(&mut self, actions: Value) -> Result<()> {
        let Remote::Firefox { context, .. } = &self.remote else {
            bail!("only Firefox is asked by WebDriver")
        };
        let params = json!({ "context": context, "actions": actions });
        self.call("input.performActions", params)
    }

    /// Do these acts, one after the other. The browser has dealt with them when this comes back.
    pub fn act(&mut self, acts: &Value) -> Result<()> {
        for act in acts.as_array().context("acts are a list")? {
            self.one(act).with_context(|| format!("doing {act}"))?;
        }
        Ok(())
    }

    fn one(&mut self, act: &Value) -> Result<()> {
        let number = |i: usize| act[i].as_i64().with_context(|| format!("a whole number at {i}"));
        let word = |i: usize| act[i].as_str().with_context(|| format!("a word at {i}"));
        match word(0)? {
            kind @ ("down" | "repeat" | "up") => self.key(kind, &keyboard::key(word(1)?)?),
            "move" => {
                self.place = (number(1)?, number(2)?);
                self.mouse("move", 0)
            }
            kind @ ("press" | "release") => {
                let button = usize::try_from(number(1)?)?;
                let (_, bit) = BUTTONS.get(button).context("a mouse has five buttons")?;
                if kind == "press" {
                    self.buttons |= bit;
                    let is_again =
                        self.pressed.is_some_and(|(at, place)| at.elapsed() < AGAIN && place == self.place);
                    self.clicks = if is_again { self.clicks + 1 } else { 1 };
                    self.pressed = Some((Instant::now(), self.place));
                } else {
                    self.buttons &= !bit;
                }
                self.mouse(kind, button)
            }
            "wheel" => self.wheel(number(1)?, number(2)?),
            "touch" => {
                let points = act[2].as_array().context("fingers")?;
                let points: Option<Vec<[i64; 3]>> = points
                    .iter()
                    .map(|one| Some([one[0].as_i64()?, one[1].as_i64()?, one[2].as_i64()?]))
                    .collect();
                self.touch(word(1)?, &points.context("a finger is `[id, x, y]`")?)
            }
            "compose" => self.compose(word(1)?, Some(number(2)?)),
            "commit" => self.compose(word(1)?, None),
            other => bail!("nobody does `{other}`"),
        }
    }

    fn key(&mut self, kind: &str, key: &Key) -> Result<()> {
        let bit = keyboard::bit(key);
        if kind == "up" {
            self.modifiers &= !bit;
        } else {
            self.modifiers |= bit;
        }
        if let Remote::Firefox { .. } = self.remote {
            let action = if kind == "up" { "keyUp" } else { "keyDown" };
            let value = key.character.to_string();
            return self.perform(
                json!([{ "type": "key", "id": "keys", "actions": [{ "type": action, "value": value }] }]),
            );
        }
        // With Control, Alt or Meta a key types nothing.
        let text = if self.modifiers & 7 == 0 { key.text.as_str() } else { "" };
        let is_webkit = matches!(self.remote, Remote::Webkit { .. });
        let modifiers = if is_webkit { for_keys_of_webkit(self.modifiers) } else { self.modifiers };
        let name = match kind {
            "up" => "keyUp",
            // Chromium is told when nothing is typed, and makes no `keypress` then.
            _ if text.is_empty() && !is_webkit => "rawKeyDown",
            _ => "keyDown",
        };
        let mut params = json!({
            "type": name, "modifiers": modifiers, "windowsVirtualKeyCode": key.number, "code": key.code, "key": key.key,
            "isKeypad": key.location == 3, "autoRepeat": kind == "repeat",
        });
        if !is_webkit {
            params["location"] = json!(key.location);
        }
        if kind != "up" {
            params["text"] = json!(text);
            params["unmodifiedText"] = json!(text);
        }
        self.call("Input.dispatchKeyEvent", params)
    }

    fn mouse(&mut self, kind: &str, button: usize) -> Result<()> {
        let (x, y) = self.place;
        if let Remote::Firefox { .. } = self.remote {
            let action = match kind {
                "move" => json!({ "type": "pointerMove", "x": x, "y": y }),
                "press" => json!({ "type": "pointerDown", "button": button }),
                _ => json!({ "type": "pointerUp", "button": button }),
            };
            let of = json!({ "pointerType": "mouse" });
            return self.perform(
                json!([{ "type": "pointer", "id": "mouse", "parameters": of, "actions": [action] }]),
            );
        }
        let held = BUTTONS.iter().find(|(_, bit)| self.buttons & bit != 0).map_or("none", |(name, _)| name);
        let name = if kind == "move" { held } else { BUTTONS[button].0 };
        let kinds = match self.remote {
            Remote::Chromium { .. } => ["mouseMoved", "mousePressed", "mouseReleased"],
            _ => ["move", "down", "up"],
        };
        let kind =
            ["move", "press", "release"].iter().position(|one| *one == kind).context("what a mouse does")?;
        let clicks = if kind == 0 { 0 } else { self.clicks };
        let params = json!({
            "type": kinds[kind], "x": x, "y": y, "button": name, "buttons": self.buttons, "modifiers": self.modifiers,
            "clickCount": clicks,
        });
        self.call("Input.dispatchMouseEvent", params)
    }

    fn wheel(&mut self, dx: i64, dy: i64) -> Result<()> {
        let ((x, y), modifiers) = (self.place, self.modifiers);
        let more = json!({ "x": x, "y": y, "deltaX": dx, "deltaY": dy, "modifiers": modifiers });
        match self.remote {
            Remote::Firefox { .. } => {
                let action = json!({ "type": "scroll", "x": x, "y": y, "deltaX": dx, "deltaY": dy });
                self.perform(json!([{ "type": "wheel", "id": "wheel", "actions": [action] }]))
            }
            Remote::Chromium { .. } => {
                let mut params = more;
                params["type"] = json!("mouseWheel");
                self.call("Input.dispatchMouseEvent", params)
            }
            Remote::Webkit { .. } => self.call("Input.dispatchWheelEvent", more),
        }
    }

    fn touch(&mut self, kind: &str, points: &[[i64; 3]]) -> Result<()> {
        let name = match kind {
            "start" => "touchStart",
            "move" => "touchMove",
            "end" => "touchEnd",
            "cancel" => "touchCancel",
            _ => bail!("no finger does `{kind}`"),
        };
        if let Remote::Firefox { .. } = self.remote {
            ensure!(kind != "cancel", "Firefox's protocol cancels no touch");
            let of = |[id, x, y]: &[i64; 3]| {
                let to = json!({ "type": "pointerMove", "x": x, "y": y });
                let steps = match kind {
                    "start" => vec![to, json!({ "type": "pointerDown", "button": 0 })],
                    "move" => vec![to],
                    _ => vec![json!({ "type": "pointerUp", "button": 0 })],
                };
                json!({ "type": "pointer", "id": format!("finger{id}"), "parameters": { "pointerType": "touch" }, "actions": steps })
            };
            return self.perform(points.iter().map(of).collect());
        }
        let is_over = matches!(kind, "end" | "cancel");
        let all: Vec<Value> = points.iter().map(|[id, x, y]| json!({ "x": x, "y": y, "id": id })).collect();
        // Chromium wants those that are still there, and WebKit those that it is about.
        let is_chromium = matches!(self.remote, Remote::Chromium { .. });
        let all = if is_chromium && is_over { Vec::new() } else { all };
        self.call("Input.dispatchTouchEvent", json!({ "type": name, "touchPoints": all }))
    }

    /// An input method shows a text that is not final, with its caret, or puts one in.
    fn compose(&mut self, text: &str, caret: Option<i64>) -> Result<()> {
        if let Remote::Firefox { marionette, .. } = &mut self.remote {
            // `nsITextInputProcessor` is what Firefox's own tests of an input method have.
            let steps = match caret {
                Some(_) => {
                    "method.setPendingCompositionString(text); if (text.length) method.appendClauseToPendingComposition(text.length, method.ATTR_RAW_CLAUSE); method.setCaretInPendingComposition(caret); method.flushPendingComposition();"
                }
                None => "method.commitCompositionWith(text);",
            };
            let script = format!(
                "const [text, caret] = arguments, front = Services.wm.getMostRecentWindow('navigator:browser'); let method = front.ofOurUser; if (!method) {{ method = front.ofOurUser = Cc['@mozilla.org/text-input-processor;1'].createInstance(Ci.nsITextInputProcessor); method.beginInputTransactionForTests(front); }} {steps} return true;"
            );
            let params = json!({ "script": script, "args": [text, caret.unwrap_or(0)] });
            return marionette.call(&mut self.last, "WebDriver:ExecuteScript", &params).map(drop);
        }
        ensure!(
            matches!(self.remote, Remote::Chromium { .. }),
            "WebKit's build has no way for an input method"
        );
        match caret {
            Some(caret) => self.call(
                "Input.imeSetComposition",
                json!({ "text": text, "selectionStart": caret, "selectionEnd": caret }),
            ),
            None => self.call("Input.insertText", json!({ "text": text })),
        }
    }
}

fn chromium(profile: &Path, last: &mut u64) -> Result<Remote> {
    let (port, path) = wait("the port of Chromium", || {
        let text = std::fs::read_to_string(profile.join("DevToolsActivePort")).ok()?;
        let (port, path) = text.split_once('\n')?;
        Some((port.parse().ok()?, path.trim().to_string()))
    })?;
    let mut remote = Remote::Chromium { socket: Socket::open(port, &path)?, session: String::new() };
    let page = wait("the page of Chromium", || {
        let all = remote.call(last, "Target.getTargets", json!({})).ok()?;
        let page = all["targetInfos"].as_array()?.iter().find(|one| one["type"] == "page" && is_ours(one))?;
        Some(page["targetId"].as_str()?.to_string())
    })?;
    let attached =
        remote.call(last, "Target.attachToTarget", json!({ "targetId": page, "flatten": true }))?;
    if let Remote::Chromium { session, .. } = &mut remote {
        *session = attached["sessionId"].as_str().context("a session")?.to_string();
    }
    remote.call(last, "Emulation.setFocusEmulationEnabled", json!({ "enabled": true }))?;
    Ok(remote)
}

/// Firefox's window in front, as with somebody before it, and the page with the focus in it.
const IN_FRONT: &str = "const front = Services.wm.getMostRecentWindow('navigator:browser'); Services.focus.activeWindow = front; front.focus(); front.gBrowser.selectedBrowser.focus(); return true;";

fn firefox(profile: &Path, last: &mut u64) -> Result<Remote> {
    // One session for both protocols: Marionette makes it, and its answer has the address of BiDi.
    let port = wait("the port of Firefox", || {
        std::fs::read_to_string(profile.join("MarionetteActivePort")).ok()?.trim().parse().ok()
    })?;
    let mut marionette = Marionette::open(port)?;
    let session = marionette.call(last, "WebDriver:NewSession", &json!({ "webSocketUrl": true }))?;
    let address = session["capabilities"]["webSocketUrl"].as_str().context("the address of BiDi")?;
    let (port, path) =
        address.strip_prefix("ws://127.0.0.1:").and_then(|rest| rest.split_once('/')).context("its port")?;
    let mut socket = Socket::open(port.parse()?, &format!("/{path}"))?;
    let mut ask = |last: &mut u64, method: &str, params: Value| -> Result<Value> {
        *last += 1;
        socket.send(&json!({ "id": *last, "method": method, "params": params }).to_string())?;
        loop {
            let answer: Value = serde_json::from_str(&socket.receive()?)?;
            if answer["id"] == *last {
                ensure!(answer["error"].is_null(), "{method}: {answer}");
                return Ok(answer["result"].clone());
            }
        }
    };
    let context = wait("the page of Firefox", || {
        let all = ask(last, "browsingContext.getTree", json!({})).ok()?;
        Some(all["contexts"].as_array()?.iter().find(|one| is_ours(one))?["context"].as_str()?.to_string())
    })?;
    marionette.call(last, "WebDriver:SwitchToWindow", &json!({ "handle": context, "focus": true }))?;
    ask(last, "browsingContext.activate", json!({ "context": context }))?;
    marionette.call(last, "Marionette:SetContext", &json!({ "value": "chrome" }))?;
    marionette.call(last, "WebDriver:ExecuteScript", &json!({ "script": IN_FRONT, "args": [] }))?;
    Ok(Remote::Firefox { socket, context, marionette })
}

/// The two pipes through which WebKit's build is spoken to.
pub fn pipes(profile: &Path) -> [PathBuf; 2] {
    PIPES.map(|name| profile.join(name))
}

fn webkit(profile: &Path, address: &str, last: &mut u64) -> Result<Remote> {
    let [into, out] = pipes(profile);
    let to = File::options().write(true).open(&into).context("opening WebKit's pipe")?;
    let from = BufReader::new(File::open(&out)?);
    let mut remote = Remote::Webkit { to, from, page: String::new() };
    remote.call(last, "Playwright.enable", json!({}))?;
    let context = remote.call(last, "Playwright.createContext", json!({}))?["browserContextId"].clone();
    let made = remote.call(last, "Playwright.createPage", json!({ "browserContextId": context }))?;
    let own = made["pageProxyId"].as_str().context("a page of WebKit")?.to_string();
    remote.call(last, "Playwright.navigate", json!({ "url": address, "pageProxyId": own }))?;
    if let Remote::Webkit { page, .. } = &mut remote {
        *page = own;
    }
    remote.call(last, "Emulation.setActiveAndFocused", json!({ "active": true }))?;
    let (width, height) = SIZE;
    let screen = json!({ "width": width, "height": height, "fixedLayout": false, "deviceScaleFactor": 1 });
    remote.call(last, "Emulation.setDeviceMetricsOverride", screen)?;
    Ok(remote)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 004 FR6: WebKit has the modifiers of a key in another order than Chromium has them, and than its own mouse.
    #[test]
    fn modifiers_change_their_order() {
        let of = |name: &str| for_keys_of_webkit(keyboard::bit(&keyboard::key(name).unwrap()));
        assert_eq!([of("Shift"), of("Control"), of("Alt"), of("Meta")], [1, 2, 4, 8]);
        assert_eq!(for_keys_of_webkit(1 | 8), 4 | 1);
    }
}
