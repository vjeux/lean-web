//! How each browser is started: without a window, with an empty profile, in the same language and time zone each time, and without
//! what it asks of the network by itself.

use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

use anyhow::{Context as _, Result, bail, ensure};

use crate::front::TAKEN;
use crate::user;

/// A browser, by the name that its input has in `external.toml`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Chromium,
    Firefox,
    Webkit,
}

/// What Firefox is told in its profile.
const FIREFOX: &str = r#"user_pref("app.normandy.enabled", false);
user_pref("app.update.auto", false);
user_pref("browser.aboutwelcome.enabled", false);
user_pref("browser.newtabpage.enabled", false);
user_pref("browser.region.update.enabled", false);
user_pref("browser.safebrowsing.malware.enabled", false);
user_pref("browser.safebrowsing.phishing.enabled", false);
user_pref("browser.search.update", false);
user_pref("dom.navigation.navigationRateLimit.count", 0);
user_pref("browser.shell.checkDefaultBrowser", false);
user_pref("browser.startup.homepage_override.mstone", "ignore");
user_pref("datareporting.healthreport.uploadEnabled", false);
user_pref("datareporting.policy.dataSubmissionEnabled", false);
user_pref("extensions.getAddons.cache.enabled", false);
user_pref("extensions.update.enabled", false);
user_pref("intl.accept_languages", "en-US");
user_pref("intl.locale.requested", "en-US");
user_pref("network.captive-portal-service.enabled", false);
user_pref("network.connectivity-service.enabled", false);
user_pref("network.dns.disablePrefetch", true);
user_pref("network.prefetch-next", false);
user_pref("network.proxy.type", 0);
user_pref("services.settings.server", "data:,");
user_pref("toolkit.telemetry.enabled", false);
"#;

/// When Firefox has looked for an update the last time, in seconds since 1970. One that is to come counts for nothing.
const LOOKED_FOR_AN_UPDATE: &str = "app.update.lastUpdateTime.background-update-timer";

const FIREFOX_WITH_WEBGPU: &str = r#"user_pref("dom.webgpu.enabled", true);
user_pref("gfx.webgpu.ignore-blocklist", true);
"#;

/// What Firefox is told when there is a proxy.
const FIREFOX_WITH_A_PROXY: &str = r#"user_pref("network.proxy.type", 1);
user_pref("network.proxy.http", "127.0.0.1");
user_pref("network.proxy.http_port", {port});
user_pref("network.proxy.ssl", "127.0.0.1");
user_pref("network.proxy.ssl_port", {port});

"#;

/// What Firefox is told when somebody is before it: how to be spoken to, and nothing that a new user is asked, for such a question takes the keys.
/// What Firefox is told of servers of HTTP/3: a port for each name of a host, and that a certificate that only its profile trusts does not keep it from them.
const FIREFOX_WITH_HTTP3: &str = r#"user_pref("network.http.http3.disable_when_third_party_roots_found", false);user_pref("network.http.http3.alt-svc-mapping-for-testing", "{mapping}");
"#;

const FIREFOX_WITH_A_USER: &str = r#"user_pref("browser.preonboarding.enabled", false);
user_pref("datareporting.policy.dataSubmissionPolicyBypassNotification", true);
user_pref("marionette.port", 0);
user_pref("remote.active-protocols", 1);
user_pref("remote.prefs.recommended", false);
user_pref("termsofuse.bypassNotification", true);
"#;

/// WebKit's build is spoken to through two pipes, which it has as its files 3 and 4: the shell opens them, and is the browser from then on.
const THROUGH_PIPES: &str = "exec \"$0\" --headless --no-startup-window --inspector-pipe 3<\"$1\" 4>\"$2\"";

/// What a browser is given beside what it has.
#[derive(Clone, Debug, Default)]
pub struct With {
    /// Somebody is before it: it is started so that it can be spoken to (`crate::user`).
    pub user: bool,
    /// The directory that has SwiftShader's driver: a page has WebGPU then, which computes on the processor.
    pub swiftshader: Option<PathBuf>,
    /// Where Firefox and WebKit's build for Linux look first for the libraries that they take from the system, and WebKit for modules of GIO.
    pub libraries: Vec<PathBuf>,
    pub modules: Option<PathBuf>,
    /// Which certificates of other servers it takes, each as a line of Firefox's file for them.
    pub trusts: Vec<String>,
    /// The port on this machine of a proxy for all other addresses than those of this machine.
    pub proxy: Option<u16>,
    /// Whether Chromium is the whole browser, which has a viewer of PDF, and not its shell.
    pub is_whole: bool,
    /// The hosts of this machine where somebody speaks HTTP/3, each with its port, and the hash of the key of their certificate, in base64.
    pub http3: Option<(Vec<(String, u16)>, String)>,
}

/// What says where SwiftShader's driver is, in the directory of the pinned Chromium that has it.
const DRIVER: &str = "vk_swiftshader_icd.json";

impl Kind {
    pub fn named(name: &str) -> Result<Kind> {
        Ok(match name {
            "chromium" => Kind::Chromium,
            "firefox" => Kind::Firefox,
            "webkit" => Kind::Webkit,
            _ => bail!("no browser `{name}`: there are chromium, firefox and webkit"),
        })
    }

    /// The program, in the directory of its input.
    fn program(self, directory: &Path, is_whole: bool) -> Result<PathBuf> {
        let program = directory.join(match self {
            Kind::Chromium if is_whole => "chrome/chrome-linux64/chrome",
            Kind::Chromium => "shell/chrome-headless-shell-linux64/chrome-headless-shell",
            Kind::Firefox => "firefox/firefox/firefox",
            Kind::Webkit => "webkit/minibrowser-wpe/bin/MiniBrowser",
        });
        ensure!(program.is_file(), "no {}", program.display());
        Ok(program)
    }

    /// The system's libraries that WebKit's build for Linux needs and a machine of ours has not, which are no input of ours: Ubuntu's, as the build's `install-dependencies.sh` names their
    /// packages. This variable says where they are, where a machine has them.
    pub const LIBRARIES: &str = "LEAN_WEB_WEBKIT_LIBRARIES";

    /// The libraries that a program needs and that are found neither beside it nor where `ld.so` looks, as `ldd` names them. WebKit's build for Linux
    /// takes many from the system, so where they are missing, WebKit was not asked, and that is what is said.
    pub fn missing_libraries(program: &Path, more: &[PathBuf]) -> Result<Vec<String>> {
        let mut paths: Vec<OsString> = more.iter().map(OsString::from).collect();
        paths.extend(of_webkit().map(OsString::from));
        paths.extend(std::env::var_os("LD_LIBRARY_PATH"));
        let output = Command::new("ldd")
            .arg(program)
            .env("LD_LIBRARY_PATH", paths.join(&OsString::from(":")))
            .output()
            .with_context(|| format!("running ldd on {}", program.display()))?;
        let text = String::from_utf8_lossy(&output.stdout);
        let missing = text.lines().filter(|line| line.ends_with("not found"));
        Ok(missing.filter_map(|line| line.split_whitespace().next()).map(str::to_string).collect())
    }

    /// The command that opens a page, with a directory for its profile, which is there and empty. A browser that can't start here is an error that says why.
    pub fn command(self, directory: &Path, profile: &Path, address: &str, with: &With) -> Result<Command> {
        let swiftshader = with.swiftshader.as_deref();
        let program = self.program(directory, with.is_whole)?;
        if let Some(driver) = swiftshader.map(|own| own.join(DRIVER)) {
            ensure!(self != Kind::Webkit, "WebKit's build for Linux has no WebGPU");
            ensure!(driver.is_file(), "no {}", driver.display());
        }
        if self == Kind::Webkit {
            let own = program.ancestors().nth(2).context("a program without a directory")?;
            let missing = Kind::missing_libraries(
                &own.join("bin/MiniBrowser"),
                &[own.join("lib"), own.join("sys/lib")],
            )?;
            ensure!(
                missing.is_empty(),
                "WebKit was not asked: {} of its libraries are not here ({}); its `install-dependencies.sh` names the packages, and `LD_LIBRARY_PATH` may say where they are",
                missing.len(),
                missing.join(", ")
            );
        }
        // WebKit's build is spoken to through two pipes, and a shell opens these.
        let is_through_pipes = with.user && self == Kind::Webkit;
        let mut command = if is_through_pipes { Command::new("sh") } else { Command::new(&program) };
        // The proxies of whoever starts it are not for this server, and nor are any other settings.
        command.env_clear();
        for kept in ["PATH", "LD_LIBRARY_PATH"] {
            command.envs(std::env::var_os(kept).map(|value| (kept, value)));
        }
        command.env("HOME", profile).env("TZ", "UTC").env("LANG", "en_US.UTF-8");
        command.env("FONTCONFIG_FILE", offer(profile)?);
        match self {
            Kind::Chromium => {
                command.args(["--no-sandbox", "--lang=en-US", "--no-first-run"]);
                if with.is_whole {
                    // The shell has no window by itself.
                    command.args(["--headless=new", "--hide-scrollbars"]);
                }
                match swiftshader {
                    None => command.arg("--disable-gpu"),
                    // It has its own copy of the driver.
                    Some(_) => command.args([
                        "--enable-unsafe-webgpu",
                        "--use-webgpu-adapter=swiftshader",
                        "--use-angle=swiftshader",
                        // Frames of videos need it here.
                        "--enable-features=Vulkan",
                        "--use-vulkan=swiftshader",
                    ]),
                };
                command.args(["--disable-background-networking", "--disable-field-trial-config"]);
                command.args(with.proxy.map(|port| format!("--proxy-server=http://127.0.0.1:{port}")));
                if !with.trusts.is_empty() || with.proxy.is_some() {
                    command.arg("--ignore-certificate-errors");
                }
                if let Some((hosts, key)) = &with.http3 {
                    let all: Vec<String> =
                        hosts.iter().map(|(host, port)| format!("{host}:{port}")).collect();
                    command.arg(format!("--origin-to-force-quic-on={}", all.join(",")));
                    // For QUIC the flag for all certificates counts for nothing.
                    command.arg(format!("--ignore-certificate-errors-spki-list={key}"));
                    // It may ask at `::1` first, and then no more: a refused datagram ends the attempt.
                    command.arg("--host-resolver-rules=MAP *.localhost 127.0.0.1");
                }
                // A page is only shown and left open when something may still ask for it.
                command.arg("--remote-debugging-port=0");
                if with.user {
                    // A WebSocket that no page opens has no origin that Chromium knows.
                    command.arg("--remote-allow-origins=*");
                }
                command.arg([OsString::from("--user-data-dir="), profile.into()].join(&OsString::new()));
                command.arg(address);
            }
            Kind::Firefox => {
                let settings = profile.join("user.js");
                let more = if swiftshader.is_some() { FIREFOX_WITH_WEBGPU } else { "" };
                let asked = if with.user { FIREFOX_WITH_A_USER } else { "" };
                let now = SystemTime::now().duration_since(UNIX_EPOCH).context("the clock is wrong")?;
                // A profile in which nobody has ever looked for an update has Firefox look for one after half a minute, and for that it tries whether it can write beside itself: a lock stayed there, and the input was not as pinned any more.
                let looked = format!("user_pref(\"{LOOKED_FOR_AN_UPDATE}\", {});\n", now.as_secs());
                let proxy = with.proxy.map_or_else(String::new, |port| {
                    FIREFOX_WITH_A_PROXY.replace("{port}", &port.to_string())
                });
                let http3 = with.http3.as_ref().map_or_else(String::new, |(hosts, _)| {
                    let all: Vec<String> =
                        hosts.iter().map(|(host, port)| format!("{host};h3=:{port}")).collect();
                    FIREFOX_WITH_HTTP3.replace("{mapping}", &all.join(","))
                });
                std::fs::write(&settings, format!("{FIREFOX}{looked}{more}{asked}{proxy}{http3}"))
                    .with_context(|| format!("writing {}", settings.display()))?;
                if !with.trusts.is_empty() {
                    std::fs::write(profile.join(TAKEN), with.trusts.concat())
                        .with_context(|| format!("writing {TAKEN}"))?;
                }
                if !with.libraries.is_empty() {
                    let mut libraries: Vec<OsString> = with.libraries.iter().map(OsString::from).collect();
                    libraries.extend(std::env::var_os("LD_LIBRARY_PATH"));
                    command.env("LD_LIBRARY_PATH", libraries.join(&OsString::from(":")));
                }
                if let Some(own) = swiftshader {
                    // Where the system's `libvulkan.so.1` looks for a driver.
                    command.env("VK_ICD_FILENAMES", own.join(DRIVER));
                }
                command.args(["--headless", "--no-remote", "--profile"]).arg(profile).arg(address);
                if with.user {
                    // Marionette, which makes the session, WebDriver BiDi, and that both may ask the browser's own window. What stands behind the last of these is taken for its value, so the address is in front.
                    command.env("MOZ_REMOTE_ALLOW_SYSTEM_ACCESS", "1");
                    command.args([
                        "--remote-debugging-port=0",
                        "--marionette",
                        "--remote-allow-system-access",
                    ]);
                }
            }
            Kind::Webkit => {
                // What `minibrowser-wpe/MiniBrowser` sets, and no sandbox, which a container may not allow.
                let own = program.ancestors().nth(2).context("a program without a directory")?;
                let of_its_own = [own.join("lib"), own.join("sys/lib")];
                let mut libraries: Vec<OsString> = with
                    .libraries
                    .iter()
                    .cloned()
                    .chain(of_its_own)
                    .chain(of_webkit())
                    .map(OsString::from)
                    .collect();
                libraries.extend(std::env::var_os("LD_LIBRARY_PATH"));
                command
                    .env("WEBKIT_EXEC_PATH", own.join("bin"))
                    .env("WEBKIT_INJECTED_BUNDLE_PATH", own.join("lib"))
                    .env("WEBKIT_INSPECTOR_RESOURCES_PATH", own.join("share"))
                    .env("WEBKIT_DISABLE_SANDBOX_THIS_IS_DANGEROUS", "1")
                    .env("LIBGL_ALWAYS_SOFTWARE", "1")
                    .env("LD_LIBRARY_PATH", libraries.join(&OsString::from(":")))
                    .envs(with.modules.as_ref().map(|own| ("GIO_EXTRA_MODULES", own)));
                if is_through_pipes {
                    // It opens the page when it is told to (`user::User::of`).
                    ensure!(
                        with.trusts.is_empty(),
                        "nobody has asked for a user of WebKit who trusts a server yet"
                    );
                    let pipes = user::pipes(profile);
                    for pipe in &pipes {
                        let made = Command::new("mkfifo").arg(pipe).status().context("running mkfifo")?;
                        ensure!(made.success(), "no pipe at {}", pipe.display());
                    }
                    command.args(["-c", THROUGH_PIPES]).arg(&program).args(pipes);
                } else {
                    command
                        .args(["--headless"])
                        .args(
                            (!with.trusts.is_empty() || with.proxy.is_some())
                                .then_some("--ignore-tls-errors"),
                        )
                        .args(with.proxy.iter().flat_map(|port| {
                            [
                                format!("--proxy=http://127.0.0.1:{port}"),
                                "--ignore-host=127.0.0.1".to_string(),
                            ]
                        }))
                        .arg(address);
                }
            }
        }
        Ok(command)
    }
}

/// The families that a system has under these names, whatever its fonts are called: CSS's own, and those that a browser takes where a page names none. Without them WebKit has no font at all there, and its text no width. Any other name
/// is of a font that isn't there.
const FAMILIES: &[&str] = &[
    "serif",
    "sans-serif",
    "monospace",
    "cursive",
    "fantasy",
    "system-ui",
    "math",
    "Times",
    "Times New Roman",
    "Helvetica",
    "Arial",
    "Courier",
    "Courier New",
    "Monospace",
];

/// The font that `space.txt` has in hexadecimal digits: its one character is a space, and every other one has its glyph for missing characters, which is as wide as an em.
pub fn space() -> Vec<u8> {
    let digits: Vec<u8> = include_bytes!("space.txt")
        .iter()
        .filter_map(|c| (*c as char).to_digit(16))
        .map(|own| own as u8)
        .collect();
    digits.chunks(2).map(|two| two[0] << 4 | two[1]).collect()
}

/// Put that font into a profile, and say where the file is that names it to fontconfig as all that there is: on Linux all three browsers ask fontconfig for the system's fonts. Where the font of a page has no glyph for a
/// character, each looks for one among these in its own way, so that with the fonts of a machine each would show what that machine has.
/// How glyphs are fitted to pixels is asked there, too, and is as in fontconfig's own files `10-hinting-slight`, `10-yes-antialias` and `11-lcdfilter-default`, which Linux systems have: without them Firefox puts glyphs on whole pixels.
fn offer(profile: &Path) -> Result<PathBuf> {
    let fonts = profile.join("fonts");
    std::fs::create_dir_all(&fonts).with_context(|| format!("creating {}", fonts.display()))?;
    std::fs::write(fonts.join("space.ttf"), space())?;
    let word = |path: &Path| path.display().to_string().replace('&', "&amp;").replace('<', "&lt;");
    let drawn = "<match target=\"pattern\"><edit name=\"hintstyle\" mode=\"append\"><const>hintslight</const></edit><edit name=\"antialias\" mode=\"append\"><bool>true</bool></edit><edit name=\"lcdfilter\" mode=\"append\"><const>lcddefault</const></edit></match>";
    let names: String = FAMILIES
        .iter()
        .map(|name| {
            format!("<alias><family>{name}</family><prefer><family>Sentence</family></prefer></alias>")
        })
        .collect();
    let says = format!(
        "<?xml version=\"1.0\"?>\n<!DOCTYPE fontconfig SYSTEM \"fonts.dtd\">\n<fontconfig><dir>{}</dir><cachedir>{}</cachedir>{names}{drawn}</fontconfig>\n",
        word(&fonts),
        word(&profile.join("fontconfig"))
    );
    let path = profile.join("fonts.conf");
    std::fs::write(&path, says).with_context(|| format!("writing {}", path.display()))?;
    Ok(path)
}

/// Where the system's libraries are that WebKit needs and the system has not (`Kind::LIBRARIES`), when somebody says so.
fn of_webkit() -> Option<PathBuf> {
    std::env::var_os(Kind::LIBRARIES).map(PathBuf::from).filter(|directory| directory.is_dir())
}
