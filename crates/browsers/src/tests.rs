use std::io::{Read as _, Write as _};
use std::net::TcpStream;

use super::*;

/// One request of the stand-in, and the body that it gets.
fn fetch(address: &str, request: &str) -> Option<String> {
    let mut stream = TcpStream::connect(address.strip_prefix("http://")?.trim_end_matches('/')).ok()?;
    stream.write_all(request.as_bytes()).ok()?;
    stream.shutdown(std::net::Shutdown::Write).ok()?;
    let mut answer = String::new();
    stream.read_to_string(&mut answer).ok()?;
    let (head, body) = answer.split_once("\r\n\r\n")?;
    head.starts_with("HTTP/1.1 200 ").then(|| body.to_string())
}

/// The browser of the other tests: this program again, which does what a page would do, or what a browser should not.
#[test]
#[ignore = "is started by the other tests"]
fn stand_in() {
    let address = std::env::var("ADDRESS").unwrap();
    let page = fetch(&address, "GET / HTTP/1.1\r\n\r\n").unwrap();
    assert!(page.contains("async function answer(question)") && page.contains("fetch(\"/question\")"));
    let _ballast: Vec<u8>;
    loop {
        let question = fetch(&address, "GET /question HTTP/1.1\r\n\r\n").unwrap();
        let said = match question.as_str() {
            r#"{"question":"hang"}"# => loop {
                std::thread::sleep(Duration::from_secs(1));
            },
            r#"{"question":"end"}"# => std::process::exit(3),
            r#"{"question":"throw"}"# => r#"{"error":"TypeError: no"}"#.to_string(),
            r#"{"question":"babble"}"# => "[object Object]".to_string(),
            r#"{"question":"undefined"}"# => "{}".to_string(),
            r#"{"question":"eat"}"# => {
                _ballast = (0..80_000_000).map(|i| i as u8).collect();
                loop {
                    std::thread::sleep(Duration::from_secs(1));
                }
            }
            r#"{"question":"file"}"# => {
                let file = fetch(&address, "GET /file?1 HTTP/1.1\r\n\r\n").unwrap();
                format!("{{\"answer\":{file}}}")
            }
            _ => question.replace("\"question\"", "\"answer\""),
        };
        fetch(&address, &format!("POST /answer HTTP/1.1\r\nContent-Length: {}\r\n\r\n{said}", said.len()))
            .unwrap();
    }
}

fn browser(milliseconds: u64) -> Browser {
    let start = |profile: &Path, address: &str, _: &With| {
        assert!(std::fs::read_dir(profile)?.next().is_none(), "the profile is not empty");
        std::fs::write(profile.join("history"), "")?;
        let mut command = Command::new(std::env::current_exe()?);
        command.args(["--exact", "tests::stand_in", "--ignored", "--nocapture"]).env("ADDRESS", address);
        Ok(command)
    };
    let site = Site::new("async function answer(question) {}").with(|request| match request.path.as_str() {
        "/file?1" => Response::new("application/json", "[7]"),
        _ => Response::status(404),
    });
    Browser::by(start, site, Limits { steps: 0, time: Duration::from_millis(milliseconds), memory: 60 })
}

/// spec 004 FR6: one browser answers many questions, each with its own answer, and gets what else it asks for.
#[test]
fn a_browser_answers_many_questions() {
    let mut browser = browser(20_000);
    for n in 0..20 {
        assert_eq!(browser.ask::<u32>(&n).unwrap(), Outcome::Answer(n));
    }
    let first = browser.open.as_ref().unwrap()._profile.0.clone();
    assert_eq!(browser.ask::<Vec<u32>>(&"file").unwrap(), Outcome::Answer(vec![7]));
    assert!(first.exists());
    drop(browser);
    assert!(!first.exists());
}

/// spec 004 FR4, FR6: what is no answer is never one. A page that hangs, throws or babbles and a browser that ends or takes too
/// much memory give that outcome for their question, and the next question gets a new browser.
#[test]
fn no_answer_is_no_agreement() {
    let mut browser = browser(4_000);
    let mut ask = |question: &str| browser.ask::<String>(&question).unwrap();
    assert_eq!(ask("throw"), Outcome::Broken("the page threw TypeError: no".into()));
    assert_eq!(ask("a"), Outcome::Answer("a".into()));
    assert_eq!(ask("babble"), Outcome::Broken("`[object Object]` is no JSON".into()));
    assert_eq!(ask("end"), Outcome::Broken("the browser ended (exit status: 3)".into()));
    assert!(matches!(ask("undefined"), Outcome::Broken(why) if why.starts_with("`{}` is no answer")));
    assert_eq!(ask("b"), Outcome::Answer("b".into()));
    if Path::new("/proc/self/status").exists() {
        assert!(matches!(ask("eat"), Outcome::OutOfMemory(used) if used > 60));
    }
    assert_eq!(ask("hang"), Outcome::OutOfTime);
    assert_eq!(ask("c"), Outcome::Answer("c".into()));
}

/// spec 004 FR6: a program whose libraries are not all there is named with them, so that a browser that could not start is said not to have been asked.
#[test]
fn missing_libraries_are_named() {
    let ls = Path::new("/bin/ls");
    if ls.is_file() && Command::new("ldd").arg(ls).output().is_ok_and(|output| output.status.success()) {
        assert_eq!(Kind::missing_libraries(ls, &[]).unwrap(), Vec::<String>::new());
    }
    let page = Kind::Webkit.command(
        Path::new("/nothing/here"),
        Path::new("/tmp"),
        "http://127.0.0.1:1/",
        &With::default(),
    );
    assert!(page.is_err_and(|why| why.to_string().starts_with("no /nothing/here/webkit")));
}

/// spec 067 FR15: with WebGPU, Chromium is not told to do without a GPU, Firefox gets the driver that comes with Chromium, and WebKit, whose build for Linux has none, is an error.
#[test]
fn webgpu_computes_on_the_processor() {
    let root = Profile::new().unwrap();
    let put = |path: &str| {
        let path = root.0.join(path);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, "").unwrap();
    };
    let shell = "shell/chrome-headless-shell-linux64";
    put(&format!("{shell}/chrome-headless-shell"));
    put("firefox/firefox/firefox");
    let swiftshader = root.0.join(shell);
    let of = |kind: Kind, swiftshader: Option<&Path>| {
        let with = With { swiftshader: swiftshader.map(Path::to_path_buf), ..With::default() };
        kind.command(&root.0, &root.0, "http://127.0.0.1:1/", &with)
    };
    assert!(of(Kind::Chromium, Some(&swiftshader)).unwrap_err().to_string().contains("vk_swiftshader"));
    put(&format!("{shell}/vk_swiftshader_icd.json"));
    let has = |command: &Command, own: &str| command.get_args().any(|argument| argument == own);
    let (with, without) =
        (of(Kind::Chromium, Some(&swiftshader)).unwrap(), of(Kind::Chromium, None).unwrap());
    assert!(has(&with, "--use-webgpu-adapter=swiftshader") && !has(&with, "--disable-gpu"));
    assert!(!has(&without, "--use-webgpu-adapter=swiftshader") && has(&without, "--disable-gpu"));
    let settings = || std::fs::read_to_string(root.0.join("user.js")).unwrap();
    let driver = |command: &Command| command.get_envs().any(|(name, _)| name == "VK_ICD_FILENAMES");
    assert!(driver(&of(Kind::Firefox, Some(&swiftshader)).unwrap()) && settings().contains("webgpu"));
    assert!(!driver(&of(Kind::Firefox, None).unwrap()) && !settings().contains("webgpu"));
}

/// spec 064 FR22: Firefox looks for a library first where a comparison has put a pinned one, too, and Chromium, which takes none from the system that a page can see, is told of none.
#[test]
fn firefox_finds_libraries_that_are_pinned() {
    let with = With { libraries: vec!["/pinned/freetype".into()], ..With::default() };
    for (kind, program, is_told) in [
        (Kind::Chromium, "shell/chrome-headless-shell-linux64/chrome-headless-shell", false),
        (Kind::Firefox, "firefox/firefox/firefox", true),
    ] {
        let root = Profile::new().unwrap();
        let program = root.0.join(program);
        std::fs::create_dir_all(program.parent().unwrap()).unwrap();
        std::fs::write(program, "").unwrap();
        let command = kind.command(&root.0, &root.0, "http://127.0.0.1:1/", &with).unwrap();
        let paths = command.get_envs().find(|(name, _)| *name == "LD_LIBRARY_PATH").and_then(|(_, own)| own);
        let first = paths.and_then(|paths| std::env::split_paths(paths).next());
        assert_eq!(first == Some("/pinned/freetype".into()), is_told);
    }
}

/// spec 062 FR14: WebKit looks for a library first where a comparison has put a pinned one, then beside itself, and then where the system has its own.
#[test]
fn libraries_that_are_pinned_come_first() {
    let root = Profile::new().unwrap();
    let own = root.0.join("webkit/minibrowser-wpe");
    std::fs::create_dir_all(own.join("bin")).unwrap();
    // A program that needs nothing that could be missing.
    std::fs::write(own.join("bin/MiniBrowser"), "").unwrap();
    let with = With { libraries: vec!["/pinned/zlib".into()], ..With::default() };
    let command = Kind::Webkit.command(&root.0, &root.0, "http://127.0.0.1:1/", &with).unwrap();
    let paths = command.get_envs().find(|(name, _)| *name == "LD_LIBRARY_PATH").and_then(|(_, own)| own);
    let paths: Vec<PathBuf> = std::env::split_paths(paths.unwrap()).collect();
    assert_eq!(paths[..3], ["/pinned/zlib".into(), own.join("lib"), own.join("sys/lib")]);
}

/// spec 064 FR22: every browser is told of one font, which has a space and nothing else, and of none of the machine's.
#[test]
fn no_font_of_the_machine_is_offered() {
    for (kind, program) in [
        (Kind::Chromium, "shell/chrome-headless-shell-linux64/chrome-headless-shell"),
        (Kind::Firefox, "firefox/firefox/firefox"),
        (Kind::Webkit, "webkit/minibrowser-wpe/bin/MiniBrowser"),
    ] {
        let root = Profile::new().unwrap();
        let program = root.0.join(program);
        std::fs::create_dir_all(program.parent().unwrap()).unwrap();
        std::fs::write(program, "").unwrap();
        let command = kind.command(&root.0, &root.0, "http://127.0.0.1:1/", &With::default()).unwrap();
        let file = command.get_envs().find(|(name, _)| *name == "FONTCONFIG_FILE").and_then(|(_, own)| own);
        let told = std::fs::read_to_string(file.unwrap()).unwrap();
        let (_, folder) = told.split_once("<dir>").unwrap();
        let folder = Path::new(folder.split_once("</dir>").unwrap().0);
        let fonts: Vec<PathBuf> =
            std::fs::read_dir(folder).unwrap().map(|entry| entry.unwrap().path()).collect();
        assert_eq!(fonts.len(), 1, "{told}");
        assert_eq!(std::fs::read(&fonts[0]).unwrap(), crate::space());
        assert_eq!(told.matches("<dir>").count(), 1);
        assert!(
            told.contains("<alias><family>serif</family><prefer><family>Sentence</family></prefer></alias>"),
            "{told}"
        );
    }
}

/// spec 003 FR7: Firefox is told that it has just looked for an update, for otherwise it writes into the directory of its input to see whether it could.
#[test]
fn firefox_looks_for_no_update() {
    let root = Profile::new().unwrap();
    let program = root.0.join("firefox/firefox/firefox");
    std::fs::create_dir_all(program.parent().unwrap()).unwrap();
    std::fs::write(program, "").unwrap();
    Kind::Firefox.command(&root.0, &root.0, "http://127.0.0.1:1/", &With::default()).unwrap();
    let settings = std::fs::read_to_string(root.0.join("user.js")).unwrap();
    let start = "user_pref(\"app.update.lastUpdateTime.background-update-timer\", ";
    let told = settings.lines().find_map(|line| line.strip_prefix(start)?.strip_suffix(");")).unwrap();
    let ago = std::time::UNIX_EPOCH + Duration::from_secs(told.parse().unwrap());
    assert!(ago.elapsed().unwrap() < Duration::from_secs(600), "{told}");
}

/// spec 003 FR7: the browsers have the names of their inputs, and one that is not there is an error.
#[test]
fn browsers_have_the_names_of_their_inputs() {
    for (name, kind) in [("chromium", Kind::Chromium), ("firefox", Kind::Firefox), ("webkit", Kind::Webkit)] {
        assert_eq!(Kind::named(name).unwrap(), kind);
        let limits = Limits { steps: 0, time: Duration::from_secs(1), memory: 100 };
        let mut browser = Browser::new(kind, Path::new("/no/such/input"), Site::new(""), limits);
        let why = browser.ask::<Value>(&1).unwrap_err().to_string();
        assert!(why.contains("no /no/such/input/"), "{why}");
    }
    assert!(Kind::named("lynx").is_err());
}

/// spec 004 FR6: somebody before a browser does what its page asks for, and the page hears why they could not.
#[test]
fn somebody_is_before_a_browser() {
    use super::{User, did, unescaped};
    assert_eq!(unescaped("%5B%22down%22%2C%22%C3%A9%22%5D").unwrap(), r#"["down","é"]"#);
    assert!(unescaped("%5").is_err() && unescaped("%zz").is_err());
    let nobody: std::sync::Mutex<Option<User>> = std::sync::Mutex::new(None);
    let said = did(&nobody, "%5B%5D");
    assert_eq!(said.body, b"nobody is before this browser yet");
}
