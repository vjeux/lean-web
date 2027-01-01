//! How the release was built: which macros its compiler was given, and where its headers are. `node.gyp`, `node.gypi` and `common.gypi` say so
//! for a target; the program prints what was chosen as `process.config`.

/// A library of C that Node is built with. Its `.gyp` says which files a target compiles, and with which macros and headers.
pub struct Library {
    /// The name of its Lean, below `Node.Gen`.
    pub module: &'static str,
    pub folder: &'static str,
    /// The files, from the folder on.
    pub files: &'static [&'static str],
    pub defines: &'static [&'static str],
    pub includes: &'static [&'static str],
}

impl Library {
    /// The module of a file: `Session` for `nghttp2_session.c`, `HelperHeader` for `nghttp2_helper.h`. What is of no file is what calls through pointers.
    pub fn module_of(&self, file: &str) -> String {
        let Some((name, kind)) = file.rsplit('/').next().unwrap_or(file).rsplit_once('.') else {
            return "ByPointer".to_string();
        };
        let own = self.module.to_lowercase();
        let name = name.strip_prefix(&format!("{own}_")).unwrap_or(name);
        let name: String =
            name.split('_').filter(|w| !w.is_empty()).map(|w| w[..1].to_uppercase() + &w[1..]).collect();
        if kind == "h" { format!("{name}Header") } else { name }
    }
}

/// The other sources that are read with Node's own: what a target of `deps` compiles for Linux.
pub const SOURCES: &[&str] = &[
    "deps/uv/src/fs-poll.c",
    "deps/uv/src/idna.c",
    "deps/uv/src/inet.c",
    "deps/uv/src/random.c",
    "deps/uv/src/strscpy.c",
    "deps/uv/src/strtok.c",
    "deps/uv/src/thread-common.c",
    "deps/uv/src/threadpool.c",
    "deps/uv/src/timer.c",
    "deps/uv/src/uv-common.c",
    "deps/uv/src/uv-data-getter-setters.c",
    "deps/uv/src/version.c",
    "deps/uv/src/unix/async.c",
    "deps/uv/src/unix/core.c",
    "deps/uv/src/unix/dl.c",
    "deps/uv/src/unix/fs.c",
    "deps/uv/src/unix/getaddrinfo.c",
    "deps/uv/src/unix/getnameinfo.c",
    "deps/uv/src/unix/loop-watcher.c",
    "deps/uv/src/unix/loop.c",
    "deps/uv/src/unix/pipe.c",
    "deps/uv/src/unix/poll.c",
    "deps/uv/src/unix/process.c",
    "deps/uv/src/unix/random-devurandom.c",
    "deps/uv/src/unix/signal.c",
    "deps/uv/src/unix/stream.c",
    "deps/uv/src/unix/tcp.c",
    "deps/uv/src/unix/thread.c",
    "deps/uv/src/unix/tty.c",
    "deps/uv/src/unix/udp.c",
    "deps/uv/src/unix/linux.c",
    "deps/uv/src/unix/procfs-exepath.c",
    "deps/uv/src/unix/proctitle.c",
    "deps/uv/src/unix/random-getrandom.c",
    "deps/uv/src/unix/random-sysctl-linux.c",
    "deps/nbytes/src/nbytes.cpp",
    "deps/merve/merve.cpp",
    "deps/ncrypto/ncrypto.cc",
    "deps/ncrypto/engine.cc",
];

/// The files of `src/` that are not compiled here, by their beginnings: the inspector itself, whose protocol is made of `deps/inspector_protocol` by a program in Python, what writes a single executable needs
/// all of LIEF's and postject's, and in the release a snapshot stands in the place of the stub. The two bindings of the inspector and its profiler are compiled: each program asks for the first one when it has
/// made `console`, and what they call of the inspector is somebody else's.
const NOT_COMPILED: &[&str] = &[
    "src/inspector/",
    "src/inspector_agent.cc",
    "src/inspector_io.cc",
    "src/inspector_socket.cc",
    "src/inspector_socket_server.cc",
    "src/node_sea_bin.cc",
    "src/node_snapshot_stub.cc",
];

/// What the headers that `deps/inspector_protocol` makes have for the bindings of the inspector: the name of a text, as `src/inspector/node_string.h` has it.
pub const PROTOCOL: (&str, &str) = (
    "node/inspector/protocol/Protocol.h",
    "#pragma once\n#include <string>\n#include \"v8-inspector.h\"\nnamespace node::inspector::protocol {\nusing String = std::string;\n}\n",
);

pub fn is_compiled(name: &str) -> bool {
    !is_left_out(name) && !NOT_COMPILED.iter().any(|start| name.starts_with(start))
}

/// Somebody whose functions and variables a program of Node uses, and whose source is not compiled here.
pub struct Owner {
    pub name: &'static str,
    /// The namespaces of its C++, or whole names in one that others have too.
    pub spaces: &'static [&'static str],
    /// How its names of C begin.
    pub beginnings: &'static [&'static str],
}

const fn owner(
    name: &'static str,
    spaces: &'static [&'static str],
    beginnings: &'static [&'static str],
) -> Owner {
    Owner { name, spaces, beginnings }
}

/// What is Node's own and not compiled here (`NOT_COMPILED`), and what its build writes as C++: `tools/js2c.cc` the files of `lib/` and `config.gypi`, and `node_mksnapshot` what Node is
/// after its own start.
pub const OF_NODE: &[&str] =
    &["Node's inspector", "Node's single executables", "Node's JavaScript", "Node's snapshot"];

/// The libraries that do what a standard says, and so are written from that and not from their source (spec 021 FR25). What stands in their headers counts for nothing.
pub const OF_A_STANDARD: &[&str] =
    &["deps/ada/", "deps/icu-small/", "deps/openssl/", "deps/simdjson/", "deps/v8/third_party/simdutf/"];

/// The files that the program of Node's own C++ has (`node-program`): `src/`, and the libraries that do what no standard describes. They share one memory: a loop of libuv is a part of an object of Node's, and
/// calls functions of Node's by their addresses.
pub fn is_of_the_program(file: &str) -> bool {
    let own = ["src/", "deps/histogram/", "deps/merve/", "deps/nbytes/", "deps/ncrypto/", "deps/uv/"];
    own.iter().any(|own| file.starts_with(own))
}

/// Whether the function that stands in this file is answered by somebody else, even where a header has its steps: one of a library that does what a standard says.
pub fn is_answered(file: &str) -> bool {
    OF_A_STANDARD.iter().any(|own| file.starts_with(own))
}

/// The functions beside the members of bindings through which a program comes to what spec 021 FR21 refuses, by their names (DEC-7).
pub const REFUSED_FUNCTIONS: &[&str] = &[
    // The bindings that nobody asks for while Node starts.
    "node::ffi::Initialize",
    "node::report::Initialize",
    "node::sea::Initialize",
    // Addons.
    "napi_module_register_by_symbol",
    "node::binding::DLOpen",
    "node::binding::DLOpenBinary",
    // A program that has a script in itself, and `--build-sea`.
    "node::sea::BuildSingleExecutable",
    "node::sea::FindSingleExecutableResource",
    "node::sea::LoadSingleExecutableApplication",
    "node::sea::WriteSingleExecutableBlob",
    // `--build-snapshot` and `--snapshot-blob`.
    "node::GenerateAndWriteSnapshotData",
    "node::SnapshotData::FromBlob",
    "node::SnapshotData::FromFile",
    // `--report-on-fatalerror` and the others.
    "node::GetNodeReport",
    "node::TriggerNodeReport",
    // `--trace-event-categories`, and what `CategorySet` does.
    "node::tracing::LegacyTracingAgent::StartTracing",
];

/// Everybody whose names no file has that is compiled here, but for the library of C, whose names the compiler's package lists.
pub const OF_OTHERS: &[Owner] = &[
    owner("V8", &["v8", "cppgc", "v8_inspector"], &[]),
    owner("C++'s library", &["std", "__cxxabiv1"], &["__cxa_", "__gxx_", "__dso_handle"]),
    owner("the compiler", &[], &["llvm.", "__cpu_model"]),
    owner("ICU", &["icu_78"], &["U_", "u_", "ucnv_", "ulocdata_", "UCNV_"]),
    owner(
        "OpenSSL",
        &[],
        &[
            "ACCESS_",
            "ASN1_",
            "BIO_",
            "BN_",
            "CRYPTO_",
            "ECDSA_",
            "EC_",
            "ENGINE_",
            "ERR_",
            "EVP_",
            "GENERAL_",
            "HMAC",
            "NETSCAPE_",
            "OBJ_",
            "OPENSSL_",
            "OSSL_",
            "OpenSSL_",
            "PEM_",
            "PKCS12_",
            "PKCS8_",
            "RAND_",
            "RSA_",
            "SSL_",
            "TLS_",
            "UI_",
            "X509",
            "d2i_",
            "i2d_",
            "ossl_check_",
        ],
    ),
    owner("llhttp", &[], &["llhttp_"]),
    owner("nghttp2", &[], &["nghttp2_"]),
    owner("c-ares", &[], &["ares_"]),
    owner("uvwasi", &[], &["uvwasi_"]),
    owner("SQLite", &[], &["sqlite3"]),
    owner("zlib", &[], &["crc32", "deflate", "inflate"]),
    owner("Brotli", &[], &["Brotli"]),
    owner("Zstandard", &[], &["ZSTD_"]),
    owner("libffi", &[], &["ffi_"]),
    owner("Abseil", &["absl"], &[]),
    // ada's header has a library in it that gives a value or why there is none.
    owner("ada", &["ada", "tl"], &[]),
    owner("simdjson", &["simdjson"], &[]),
    owner("simdutf", &["simdutf"], &[]),
    owner("Node's inspector", &["node::inspector"], &[]),
    owner(
        "Node's single executables",
        &[
            "node::sea::BuildSingleExecutable",
            "node::sea::FindSingleExecutableBlob",
            "node::sea::IsSingleExecutable",
        ],
        &[],
    ),
    owner(
        "Node's JavaScript",
        &[
            "node::builtins::BuiltinLoader::GetConfig",
            "node::builtins::BuiltinLoader::LoadJavaScriptSource",
            "node::builtins::RegisterExternalReferencesForInternalizedBuiltinCode",
        ],
        &[],
    ),
    owner("Node's snapshot", &["node::SnapshotBuilder::GetEmbeddedSnapshotData"], &[]),
];

/// What Node's own C++ and the C++ beside it is compiled with: `node.gyp`, target `libnode`, and `node.gypi`.
pub const FOR_NODE: &[&str] = &[
    "NODE_ARCH=\"x64\"",
    "NODE_PLATFORM=\"linux\"",
    "NODE_WANT_INTERNALS=1",
    "NODE_ARCHITECTURE=\"x64\"",
    "__POSIX__",
    "NODE_USE_V8_PLATFORM=1",
    "NODE_HAVE_I18N_SUPPORT=1",
    "NODE_BUNDLED_ZLIB",
    "NODE_BUNDLED_ZSTD",
    "HAVE_OPENSSL=1",
    "HAVE_INSPECTOR=1",
    "HAVE_AMARO=1",
    "HAVE_SQLITE=1",
    "HAVE_FFI=1",
    "NODE_SHARED_FFI=0",
    "HAVE_LIEF=1",
    "NODE_OPENSSL_CONF_NAME=nodejs_conf",
    "NODE_RELEASE_URLBASE=\"https://nodejs.org/download/release/\"",
    "NODE_OPENSSL_SYSTEM_CERT_PATH=\"\"",
    "ICU_NO_USER_DATA_OVERRIDE",
    "V8_ENABLE_WEBASSEMBLY=1",
    "V8_INTL_SUPPORT=1",
    "OPENSSL_NO_QUIC=1",
    "OPENSSL_API_COMPAT=0x10100000L",
    "SQLITE_ENABLE_SESSION=1",
    "SQLITE_ENABLE_PREUPDATE_HOOK=1",
    "_GNU_SOURCE",
];

/// Where its headers are.
pub const HEADERS: &[&str] = &[
    "src",
    "deps/v8/include",
    "deps/uv/include",
    "deps/ncrypto",
    "deps/merve",
    "deps/nbytes/include",
    "deps/histogram/include",
    "deps/nghttp2/lib/includes",
    "deps/cares/include",
    "deps/cares/src/lib",
    "deps/cares/config/linux",
    "deps/llhttp/include",
    "deps/uvwasi/include",
    "deps/zlib",
    "deps/brotli/c/include",
    "deps/zstd/lib",
    "deps/openssl/config/archs/linux-x86_64/asm/include",
    "deps/openssl/openssl/include",
    "deps/sqlite",
    "deps/simdjson",
    "deps/v8/third_party/simdutf",
    "deps/v8/third_party/abseil-cpp",
    "deps/icu-small/source/common",
    "deps/icu-small/source/i18n",
    "deps/ada",
    "deps/googletest/include",
    "deps/libffi/src/x86",
    "deps/LIEF/include",
];

/// What `deps/libffi/generate-headers.py` puts into `ffi.h.in` for Linux on x86-64, so that it is `ffi.h`.
pub const FFI: &[(&str, &str)] = &[
    ("@FFI_EXEC_TRAMPOLINE_TABLE@", "0"),
    ("@FFI_VERSION_NUMBER@", "30802"),
    ("@FFI_VERSION_STRING@", "3.8.2"),
    ("@HAVE_LONG_DOUBLE@", "1"),
    ("@TARGET@", "X86_64"),
    ("@VERSION@", "3.8.2"),
];

/// What the C of `deps` is compiled with, by the folder of each: the macros, and where headers are.
pub const FOR_C: &[(&str, &[&str], &[&str])] = &[(
    "deps/uv/",
    &["_GNU_SOURCE", "_LARGEFILE_SOURCE", "_FILE_OFFSET_BITS=64"],
    &["deps/uv/include", "deps/uv/src"],
)];

/// The functions whose only step is an instruction that lets the processor wait a little, `PAUSE` on x86-64, which changes neither memory nor a register: their names, their files, and how the source has that
/// instruction. clang's tree has an `asm` without its text, so a test holds these to the source.
pub const PAUSES: &[(&str, &str, &str)] = &[(
    "uv__cpu_relax",
    "deps/uv/src/unix/async.c",
    "#if defined(__i386__) || defined(__x86_64__)\n  __asm__ __volatile__ (\"rep; nop\" ::: \"memory\");",
)];

/// A function that saves a pointer which nobody may have written yet, and puts it back, whatever it is. C++ gives a read of such a pointer no meaning.
pub struct PutBack {
    pub name: &'static str,
    pub file: &'static str,
    /// How its definition begins.
    pub begins: &'static str,
    /// The place in Lean of what it saves.
    pub place: &'static str,
    /// The place where it has it in the meantime, when that is a part of an object, from which a lambda puts it back.
    pub kept: Option<&'static str>,
    /// Where it has it in the meantime.
    pub saved: &'static str,
    /// What it does with it.
    pub steps: &'static [&'static str],
}

pub const PUT_BACK: &[PutBack] = &[
    PutBack {
        name: "uv_loop_init",
        file: "deps/uv/src/unix/loop.c",
        begins: "int uv_loop_init(",
        place: "at_uv_loop_s_data",
        kept: None,
        saved: "saved_data",
        steps: &[
            "  saved_data = loop->data;\n  memset(loop, 0, sizeof(*loop));\n  loop->data = saved_data;\n",
        ],
    },
    PutBack {
        name: "CloseHandle",
        file: "src/env-inl.h",
        begins: "inline void Environment::CloseHandle(",
        place: "at_uv_handle_s_data",
        kept: Some("at_CloseHandle_CloseData_original_data"),
        saved: "original_data",
        steps: &[
            "  handle->data = new CloseData { this, callback, handle->data };\n",
            "    handle->data = data->original_data;\n",
        ],
    },
];

/// The libraries whose functions are Lean functions by themselves as well, each made from its C and compared with that (spec 021 FR25): what they do is in no standard.
pub const LIBRARIES: &[Library] = &[
    // `deps/histogram/histogram.gyp`, target `histogram`. On a processor with AVX2 one function adds up the counts with vectors, and gives the same: this is the way that every processor has.
    Library {
        module: "Histogram",
        folder: "deps/histogram/src",
        files: &["hdr_histogram.c"],
        defines: &["_GNU_SOURCE", "HDR_DISABLE_AVX2", "HDR_MALLOC_INCLUDE=\"hdr_malloc.h\"", "NDEBUG"],
        includes: &["deps/histogram/include", "deps/histogram/src"],
    },
];

use std::path::Path;

use crate::preprocess::{Files, Preprocessor};

/// The macros of the release for Linux on x86-64.
const DEFINES: &[&str] = &[
    // The compiler's own.
    "__cplusplus 202002L",
    "__linux__ 1",
    "__linux 1",
    "linux 1",
    "__unix__ 1",
    "__gnu_linux__ 1",
    "__x86_64__ 1",
    "__x86_64 1",
    "__LP64__ 1",
    "__clang__ 1",
    "__clang_major__ 20",
    "__GNUC__ 4",
    "__GNUC_MINOR__ 2",
    "__BYTE_ORDER__ 1234",
    "__ORDER_LITTLE_ENDIAN__ 1234",
    "__ORDER_BIG_ENDIAN__ 4321",
    "__SIZEOF_INT128__ 16",
    "__CHAR_BIT__ 8",
    "NDEBUG 1",
    // `node.gyp`, target `libnode`, and `node.gypi`.
    "NODE_ARCH \"x64\"",
    "NODE_PLATFORM \"linux\"",
    "NODE_WANT_INTERNALS 1",
    "NODE_ARCHITECTURE \"x64\"",
    "__POSIX__",
    "NODE_USE_V8_PLATFORM 1",
    "NODE_HAVE_I18N_SUPPORT 1",
    "NODE_BUNDLED_ZLIB",
    "NODE_BUNDLED_ZSTD",
    "HAVE_OPENSSL 1",
    "HAVE_INSPECTOR 1",
    "HAVE_AMARO 1",
    "HAVE_SQLITE 1",
    "HAVE_FFI 1",
    "NODE_SHARED_FFI 0",
    "HAVE_LIEF 1",
    "NODE_OPENSSL_CONF_NAME nodejs_conf",
    "NODE_RELEASE_URLBASE \"https://nodejs.org/download/release/\"",
    "NODE_OPENSSL_SYSTEM_CERT_PATH \"\"",
    "ICU_NO_USER_DATA_OVERRIDE",
    "V8_ENABLE_WEBASSEMBLY 1",
    "V8_INTL_SUPPORT 1",
    // Node's QUIC and DTLS are not built: `node_use_quic` and `node_use_dtls` of `process.config` are false.
    "OPENSSL_NO_QUIC 1",
    "OPENSSL_API_COMPAT 0x10100000L",
    // What the headers that are not here would define.
    "CHAR_MIN (-128)",
    "UINT8_MAX 255",
    "UINT16_MAX 65535",
    "UINT32_MAX 4294967295U",
    "UINT64_MAX 18446744073709551615UL",
    "INT8_MAX 127",
    "INT16_MAX 32767",
    "INT32_MAX 2147483647",
    "INT32_MIN (-2147483647 - 1)",
    "INT64_MAX 9223372036854775807L",
    "INT64_MIN (-9223372036854775807L - 1)",
    "INT_MAX 2147483647",
    "INT_MIN (-2147483647 - 1)",
    "UINT_MAX 4294967295U",
    "SIZE_MAX 18446744073709551615UL",
    "SSIZE_MAX 9223372036854775807L",
    "PRIu64 \"lu\"",
    "PRId64 \"ld\"",
    "PRIx64 \"lx\"",
    "PRIu32 \"u\"",
    "PRId32 \"d\"",
    "PRIuPTR \"lu\"",
    "PRIxPTR \"lx\"",
    "PRIx32 \"x\"",
    "PRIu8 \"u\"",
    "PRIu16 \"u\"",
    "U_ICUDATA_NAME \"icudt78l\"",
    "NULL nullptr",
    "offsetof(t, f) __builtin_offsetof(t, f)",
    "assert(x) ((void) 0)",
];

/// Where `#include` looks, in the order of the release's targets.
const INCLUDES: &[&str] = &[
    "src",
    "deps/v8/include",
    "deps/uv/include",
    "deps/ncrypto",
    "deps/nbytes/include",
    "deps/histogram/include",
    "deps/nghttp2/lib/includes",
    "deps/cares/include",
    "deps/llhttp/include",
    "deps/uvwasi/include",
    "deps/zlib",
    "deps/brotli/c/include",
    "deps/zstd/lib",
    // What OpenSSL's build makes for a machine stands in the place of what would choose it.
    "deps/openssl/config/archs/linux-x86_64/asm/include",
    "deps/openssl/openssl/include",
    "deps/sqlite",
];

/// The macros that stay as calls, since they say more than what they expand to: an assertion, a definition of a member, a trace.
pub const KEPT: &[&str] = &[
    "CHECK",
    "CHECK_EQ",
    "CHECK_NE",
    "CHECK_LT",
    "CHECK_LE",
    "CHECK_GT",
    "CHECK_GE",
    "CHECK_NULL",
    "CHECK_NOT_NULL",
    "CHECK_IMPLIES",
    "DCHECK",
    "DCHECK_EQ",
    "DCHECK_NE",
    "DCHECK_LT",
    "DCHECK_LE",
    "DCHECK_GT",
    "DCHECK_GE",
    "DCHECK_NULL",
    "DCHECK_NOT_NULL",
    "DCHECK_IMPLIES",
    "DCHECK_IS_SNAPSHOT_SLOT",
    "ABORT",
    "UNREACHABLE",
    "NODE_BINDING_CONTEXT_AWARE_INTERNAL",
    "NODE_BINDING_PER_ISOLATE_INIT",
    "NODE_BINDING_EXTERNAL_REFERENCE",
    "NODE_DEFINE_STRING_CONSTANT",
    "FIXED_ONE_BYTE_STRING",
    "TRACE_EVENT0",
    "TRACE_EVENT1",
    "TRACE_EVENT2",
    "TRACE_EVENT_BEGIN0",
    "TRACE_EVENT_BEGIN1",
    "TRACE_EVENT_END0",
    "TRACE_EVENT_END1",
    "TRACE_EVENT_INSTANT0",
    "TRACE_EVENT_INSTANT1",
    "TRACE_EVENT_INSTANT2",
    "TRACE_EVENT_NESTABLE_ASYNC_BEGIN0",
    "TRACE_EVENT_NESTABLE_ASYNC_BEGIN1",
    "TRACE_EVENT_NESTABLE_ASYNC_BEGIN2",
    "TRACE_EVENT_NESTABLE_ASYNC_END0",
    "TRACE_EVENT_NESTABLE_ASYNC_END1",
    "TRACE_EVENT_NESTABLE_ASYNC_END2",
    "TRACE_COUNTER1",
    "TRACE_COUNTER2",
    "FS_SYNC_TRACE_BEGIN",
    "FS_SYNC_TRACE_END",
    "FS_ASYNC_TRACE_BEGIN0",
    "FS_ASYNC_TRACE_BEGIN1",
    "FS_ASYNC_TRACE_BEGIN2",
    "FS_ASYNC_TRACE_END0",
    "FS_ASYNC_TRACE_END1",
    "FS_ASYNC_TRACE_END2",
    "FS_DIR_SYNC_TRACE_BEGIN",
    "FS_DIR_SYNC_TRACE_END",
    "FS_DIR_ASYNC_TRACE_BEGIN0",
    "FS_DIR_ASYNC_TRACE_BEGIN1",
    "FS_DIR_ASYNC_TRACE_END0",
    "FS_DIR_ASYNC_TRACE_END1",
    "V8_FALLTHROUGH",
    "TRACK_V8_FAST_API_CALL",
];

/// Macros that say here what is asked of them: the constant's name and its value.
const FIXED: &[&str] = &[
    "NODE_DEFINE_CONSTANT(target, constant) NODE_DEFINE_CONSTANT_(target, #constant, constant)",
    "NODE_DEFINE_HIDDEN_CONSTANT(target, constant) NODE_DEFINE_HIDDEN_CONSTANT_(target, #constant, constant)",
];

/// A preprocessor with what every file of the release is compiled with.
pub fn preprocessor<'a>(root: &Path, files: &'a mut Files) -> Preprocessor<'a> {
    let mut p = Preprocessor::new(root, INCLUDES, KEPT, files);
    DEFINES.iter().for_each(|line| p.define(line));
    FIXED.iter().for_each(|line| p.fix(line));
    for line in include_str!("linux-x64.h").lines() {
        if let Some(line) = line.strip_prefix("#define ") {
            p.define(line);
        }
    }
    p
}

/// Whether a file is no part of the release: `v8_use_perfetto`, `node_use_quic` and `node_use_dtls` of `process.config` are false.
pub fn is_left_out(name: &str) -> bool {
    name.contains("perfetto") || name.starts_with("src/quic/") || name.starts_with("src/dtls/")
}
