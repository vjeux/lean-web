//! How each browser is started: without a window, with an empty profile, in the same language and time zone each time, and without
//! what it asks of the network by itself.

use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

use anyhow::{Context as _, Result, bail, ensure};

use crate::front::TAKEN;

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

/// What a browser is given beside what it has.
#[derive(Clone, Debug, Default)]
pub struct With {
    /// The directory that has SwiftShader's driver: a page has WebGPU then, which computes on the processor.
    pub swiftshader: Option<PathBuf>,
    /// Where WebKit's build for Linux looks first for the libraries that it takes from the system, and for modules of GIO.
    pub libraries: Vec<PathBuf>,
    pub modules: Option<PathBuf>,
    /// Which certificates of other servers it takes, each as a line of Firefox's file for them.
    pub trusts: Vec<String>,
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
    fn program(self, directory: &Path) -> Result<PathBuf> {
        let program = directory.join(match self {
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
        let program = self.program(directory)?;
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
        let mut command = Command::new(&program);
        // The proxies of whoever starts it are not for this server, and nor are any other settings.
        command.env_clear();
        for kept in ["PATH", "LD_LIBRARY_PATH"] {
            command.envs(std::env::var_os(kept).map(|value| (kept, value)));
        }
        command.env("HOME", profile).env("TZ", "UTC").env("LANG", "en_US.UTF-8");
        match self {
            Kind::Chromium => {
                command.args(["--no-sandbox", "--lang=en-US", "--no-first-run"]);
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
                if !with.trusts.is_empty() {
                    command.arg("--ignore-certificate-errors");
                }
                // A page is only shown and left open when something may still ask for it.
                command.arg("--remote-debugging-port=0");
                command.arg([OsString::from("--user-data-dir="), profile.into()].join(&OsString::new()));
                command.arg(address);
            }
            Kind::Firefox => {
                let settings = profile.join("user.js");
                let more = if swiftshader.is_some() { FIREFOX_WITH_WEBGPU } else { "" };
                let now = SystemTime::now().duration_since(UNIX_EPOCH).context("the clock is wrong")?;
                // A profile in which nobody has ever looked for an update has Firefox look for one after half a minute, and for that it tries whether it can write beside itself: a lock stayed there, and the input was not as pinned any more.
                let looked = format!("user_pref(\"{LOOKED_FOR_AN_UPDATE}\", {});\n", now.as_secs());
                std::fs::write(&settings, format!("{FIREFOX}{looked}{more}"))
                    .with_context(|| format!("writing {}", settings.display()))?;
                if !with.trusts.is_empty() {
                    std::fs::write(profile.join(TAKEN), with.trusts.concat())
                        .with_context(|| format!("writing {TAKEN}"))?;
                }
                if let Some(own) = swiftshader {
                    // Where the system's `libvulkan.so.1` looks for a driver.
                    command.env("VK_ICD_FILENAMES", own.join(DRIVER));
                }
                command.args(["--headless", "--no-remote", "--profile"]).arg(profile).arg(address);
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
                    .envs(with.modules.as_ref().map(|own| ("GIO_EXTRA_MODULES", own)))
                    .args(["--headless"])
                    .args((!with.trusts.is_empty()).then_some("--ignore-tls-errors"))
                    .arg(address);
            }
        }
        Ok(command)
    }
}

/// Where the system's libraries are that WebKit needs and the system has not (`Kind::LIBRARIES`), when somebody says so.
fn of_webkit() -> Option<PathBuf> {
    std::env::var_os(Kind::LIBRARIES).map(PathBuf::from).filter(|directory| directory.is_dir())
}
