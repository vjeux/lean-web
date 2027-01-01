//! What of each source a browser runs, and with which calls it begins (spec 062 FR17).

use crate::compile::{Library, OfC, OfRust};

/// A library that a browser has, and the names with which its calls begin.
pub struct Used {
    pub library: Library,
    /// By the end of what a linker calls them: Rust has a number of the crate before it.
    pub starts: &'static [&'static str],
    /// What it calls that is in none of its files here: functions of C's library by their names, and what is Rust's own by a part of it that they are in.
    pub others: &'static [&'static str],
    /// Functions of a decoder that do something which its standard does not say, and that the library follows, each with its file.
    pub followed: &'static [(&'static str, &'static [&'static str])],
}

pub struct Text {
    /// Its name in `external.toml`.
    pub name: &'static str,
    /// The browser's own files between a stream of the web and the encoder: there every function counts, for the headers that a compiler would need are not here.
    pub own: &'static [&'static str],
    pub used: &'static [Used],
    /// Files of which a standard says what they do, by the beginnings of their paths: the decoders and the checksums. How they do otherwise is in `docs/disagreements.md`.
    pub of_a_standard: &'static [&'static str],
    /// What does not count though the code of the browser comes to it: functions by their names, or all of a file, each group with why.
    pub closed: &'static [(&'static str, &'static [&'static str])],
}

/// Why something does not count that the code of a browser comes to (`units::scope`): its settings never do.
const OF_ANOTHER_LEVEL: &str = "nothing that a browser or Node does reaches it: it is for another level";
const OF_ANOTHER_QUALITY: &str = "nothing that a browser or Node does reaches it: it is for another quality";
const OF_A_STRATEGY: &str =
    "nothing that a browser or Node does reaches it: it is for a strategy that nobody asks for";
const OF_A_FLUSH: &str = "nothing that a browser or Node does reaches it: nobody asks for a flush or for metadata between two pieces";
const OF_A_DICTIONARY: &str =
    "nothing that a browser or Node does reaches it: nobody gives a shared dictionary";
const OF_BASE64: &str =
    "nothing that a browser or Node does reaches it: the mode for texts with base64 is off";
const OF_A_HEADER: &str = "nothing that a browser or Node does reaches it: nobody gives a header for gzip";
const FOR_DEBUGGING: &str =
    "nothing that a browser or Node does reaches it: it does something only in a build for debugging";
const OF_AN_ERROR: &str =
    "nothing that a browser or Node does reaches it: no browser calls it with what it refuses";
const OF_APPLE: &str = "nothing that a browser or Node does reaches it: it is for Apple's systems";
const OF_FIREFOX_ITSELF: &str = "nothing that a browser or Node does reaches it: only Firefox's own pages and pdf.js may make it, which are no pages of the web";
const OF_ANOTHER_HASH: &str =
    "nothing that a browser or Node does reaches it: Chromium has a hash of its own";
const ITS_OWN_WORDS: &str =
    "nothing that a browser or Node does reaches it: the browser has words of its own for an error";

/// Or it does nothing that a program could see (spec 062 DEC-8).
const MEMORY: &str = "spec 062 DEC-8: it takes memory, looks into it or gives it back";
const A_NAME: &str = "spec 062 DEC-8: it only makes a name, for a function, a type or what the language has";
const NOBODY_ASKS: &str = "spec 062 DEC-8: it says something of the input that no browser asks for";
const A_PROCESSOR: &str =
    "spec 062 DEC-8: it gives what another function here gives, on some processors faster";
/// The fourth stream of literals is decoded with the other three or between them (`HUF_4X2_4WAY`), and each of the four gives the same either way.
const AN_ORDER: (&str, &[&str]) = (
    "spec 062 DEC-8: it says in which order something is done that comes out the same in any",
    &["HUF_4X2_4WAY", "HUF_4X2_3WAY"],
);

/// Or the standard has it.
const THE_STREAMS: &str = "in compression: the object with its two streams";

/// The files of zlib that its compressor is in.
const OF_ZLIB: [&str; 5] = ["deflate.c", "trees.c", "adler32.c", "crc32.c", "zutil.c"];

/// What Zstandard's reference decoder lets through (`Compression/Zstd/Loose.lean`, `Wrapped.lean`), and how far its buffer reaches (`History`).
const LOOSE: &[(&str, &[&str])] = &[
    (
        "common/bitstream.h",
        &[
            "BIT_initDStream",
            "BIT_lookBits",
            "BIT_lookBitsFast",
            "BIT_skipBits",
            "BIT_reloadDStream_internal",
            "BIT_reloadDStreamFast",
            "BIT_reloadDStream",
            "BIT_endOfDStream",
        ],
    ),
    ("common/entropy_common.c", &["FSE_readNCount_body"]),
    (
        "decompress/huf_decompress.c",
        &[
            "HUF_initFastDStream",
            "HUF_DecompressFastArgs_init",
            "HUF_initRemainingDStream",
            "HUF_decodeSymbolX1",
            "HUF_decodeStreamX1",
            "HUF_decompress1X1_usingDTable_internal_body",
            "HUF_decompress4X1_usingDTable_internal_body",
            "HUF_decompress4X1_usingDTable_internal_fast_c_loop",
            "HUF_decompress4X1_usingDTable_internal_fast",
            "HUF_decodeSymbolX2",
            "HUF_decodeLastSymbolX2",
            "HUF_decodeStreamX2",
            "HUF_decompress1X2_usingDTable_internal_body",
            "HUF_decompress4X2_usingDTable_internal_body",
            "HUF_decompress4X2_usingDTable_internal_fast_c_loop",
            "HUF_decompress4X2_usingDTable_internal_fast",
            "algoTime",
            "HUF_selectDecoder",
        ],
    ),
    ("decompress/zstd_decompress_block.c", &["ZSTD_checkContinuity"]),
];

/// The decoder of Zstandard, whose standard says what most of it does.
const fn zstandard(folder: &'static str) -> Used {
    Used {
        library: Library::C(OfC {
            folder,
            files: &[
                "common/entropy_common.c",
                "decompress/huf_decompress.c",
                "decompress/zstd_decompress_block.c",
            ],
            defines: &["XXH_NAMESPACE=ZSTD_", "DEBUGLEVEL=0"],
            includes: &["decompress"],
            moved: &[],
        }),
        starts: &[],
        others: &[],
        followed: LOOSE,
    }
}

/// What an encoder of zlib does that no stream of the web asks for.
const STRATEGIES: (&str, &[&str]) =
    (OF_A_STRATEGY, &["deflate_rle", "deflate_huff", "Z_FIXED", "Z_HUFFMAN_ONLY", "Z_RLE", "Z_FILTERED"]);
const FLUSHES: (&str, &[&str]) = (OF_A_FLUSH, &["_tr_align", "Z_PARTIAL_FLUSH", "Z_FULL_FLUSH", "Z_BLOCK"]);
const LEVELS: (&str, &[&str]) =
    (OF_ANOTHER_LEVEL, &["deflate_stored", "deflate_fast", "Z_DEFAULT_COMPRESSION"]);
const HEADERS: (&str, &[&str]) =
    (OF_A_HEADER, &["EXTRA_STATE", "NAME_STATE", "COMMENT_STATE", "HCRC_STATE", "HCRC_UPDATE"]);
const ERRORS: (&str, &[&str]) =
    (OF_AN_ERROR, &["Z_STREAM_ERROR", "Z_MEM_ERROR", "Z_VERSION_ERROR", "ZLIB_VERSION", "MAX_MEM_LEVEL"]);
const ASKED_BY_NOBODY: (&str, &[&str]) =
    (NOBODY_ASKS, &["detect_data_type", "Z_BINARY", "Z_TEXT", "Z_UNKNOWN"]);
const NAMES: (&str, &[&str]) = (A_NAME, &["zmemcpy", "zmemzero", "Z_NULL"]);

pub const TEXTS: &[Text] = &[
    Text {
        name: "chromium-compression",
        own: &[
            "compression_format.cc",
            "compression_stream.cc",
            "decompression_stream.cc",
            "deflate_transformer.cc",
            "inflate_transformer.cc",
            "deflate_transformer.h",
            "inflate_transformer.h",
        ],
        used: &[Used {
            library: Library::C(OfC {
                folder: "",
                files: &OF_ZLIB,
                // As `BUILD.gn` has it for Linux on x86-64, but for those of the checksums, for which it has a second function with the same result.
                defines: &[
                    "ZLIB_IMPLEMENTATION",
                    "DEFLATE_CHUNK_WRITE_64LE",
                    "DEFLATE_COMPARE256_64LE",
                    "DEFLATE_SLIDE_HASH_SSE2",
                ],
                includes: &[""],
                moved: &[("insert_string.h", "contrib/optimizations/insert_string.h")],
            }),
            starts: &["Cr_z_deflateInit2_", "Cr_z_deflate", "Cr_z_deflateEnd"],
            others: &["malloc", "free"],
            followed: &[],
        }],
        of_a_standard: &["adler32.c", "crc32.c", "crc32.h"],
        closed: &[
            LEVELS,
            STRATEGIES,
            FLUSHES,
            HEADERS,
            ERRORS,
            ASKED_BY_NOBODY,
            NAMES,
            (
                MEMORY,
                &[
                    "CompressionStream::Trace",
                    "DecompressionStream::Trace",
                    "DeflateTransformer::Trace",
                    "DeflateTransformer::~DeflateTransformer",
                    "InflateTransformer::Trace",
                    "InflateTransformer::~InflateTransformer",
                    "deflateEnd",
                    "zcalloc (3)",
                    "zcfree (3)",
                    "ZALLOC",
                    "ZFREE",
                    "TRY_FREE",
                    "WINDOW_PADDING",
                    "WIN_INIT",
                    "DeflateTransformer::GetScriptState",
                    "InflateTransformer::GetScriptState",
                ],
            ),
            (OF_A_DICTIONARY, &["PRESET_DICT"]),
            (OF_ANOTHER_HASH, &["UPDATE_HASH"]),
            (A_PROCESSOR, &["read16", "compare256_diff", "slide_hash_simd"]),
            (
                THE_STREAMS,
                &[
                    "CompressionStream::Create",
                    "CompressionStream::readable",
                    "CompressionStream::writable",
                    "DecompressionStream::Create",
                    "DecompressionStream::readable",
                    "DecompressionStream::writable",
                ],
            ),
            (ITS_OWN_WORDS, &["z_errmsg", "ERR_MSG", "ERR_RETURN"]),
        ],
    },
    Text {
        name: "webkit-compression",
        own: &[
            "CompressionStream.cpp",
            "CompressionStreamEncoder.cpp",
            "DecompressionStreamDecoder.cpp",
            "ZStream.cpp",
            "CompressionStreamEncoder.h",
            "DecompressionStreamDecoder.h",
            "ZStream.h",
        ],
        used: &[],
        of_a_standard: &[],
        closed: &[
            (MEMORY, &["CompressionStream::~CompressionStream", "ZStream::ZStream", "ZStream::~ZStream"]),
            (OF_APPLE, &["CompressionStream::CompressionStream", "CompressionStream::initializeIfNecessary"]),
        ],
    },
    Text {
        name: "ubuntu-zlib",
        own: &[],
        used: &[Used {
            library: Library::C(OfC {
                folder: "original/zlib-1.3.dfsg",
                files: &OF_ZLIB,
                defines: &[],
                includes: &[""],
                moved: &[],
            }),
            starts: &["deflateInit2_", "deflate", "deflateEnd"],
            others: &["malloc", "free"],
            followed: &[],
        }],
        of_a_standard: &[
            "original/zlib-1.3.dfsg/adler32.c",
            "original/zlib-1.3.dfsg/crc32.c",
            "original/zlib-1.3.dfsg/crc32.h",
        ],
        closed: &[
            LEVELS,
            STRATEGIES,
            FLUSHES,
            HEADERS,
            ERRORS,
            ASKED_BY_NOBODY,
            NAMES,
            (MEMORY, &["deflateEnd", "zcalloc (3)", "zcfree (3)", "ZALLOC", "ZFREE", "TRY_FREE", "WIN_INIT"]),
            (OF_A_DICTIONARY, &["PRESET_DICT"]),
            (ITS_OWN_WORDS, &["z_errmsg", "ERR_MSG", "ERR_RETURN"]),
        ],
    },
    Text {
        name: "firefox-compression",
        own: &[
            "dom/compression/BaseAlgorithms.cpp",
            "dom/compression/CompressionStream.cpp",
            "dom/compression/DecompressionStream.cpp",
            "dom/compression/FormatBrotli.cpp",
            "dom/compression/FormatZlib.cpp",
            "dom/compression/FormatZstd.cpp",
            "dom/compression/BaseAlgorithms.h",
            "dom/compression/CompressionStream.h",
            "dom/compression/DecompressionStream.h",
            "dom/compression/FormatBrotli.h",
            "dom/compression/FormatZlib.h",
            "dom/compression/FormatZstd.h",
        ],
        used: &[
            Used {
                library: Library::Rust(OfRust {
                    folder: "third_party/rust/zlib-rs",
                    name: "zlib_rs",
                    features: &["std", "rust-allocator"],
                }),
                starts: &["7zlib_rs7deflate4init", "7zlib_rs7deflate7deflate", "7zlib_rs7deflate3end"],
                others: &[
                    "_4core",
                    "_3std",
                    "_5alloc",
                    "___rustc",
                    "rust_eh_personality",
                    "_10std_detect",
                    "memcpy",
                    "memmove",
                    "memset",
                    "memcmp",
                    "strlen",
                ],
                followed: &[],
            },
            Used {
                library: Library::C(OfC {
                    folder: "modules/brotli",
                    files: &[
                        "common/constants.c",
                        "common/context.c",
                        "common/dictionary.c",
                        "common/platform.c",
                        "common/shared_dictionary.c",
                        "common/transform.c",
                        "enc/backward_references.c",
                        "enc/backward_references_hq.c",
                        "enc/bit_cost.c",
                        "enc/block_splitter.c",
                        "enc/brotli_bit_stream.c",
                        "enc/cluster.c",
                        "enc/command.c",
                        "enc/compound_dictionary.c",
                        "enc/compress_fragment.c",
                        "enc/compress_fragment_two_pass.c",
                        "enc/dictionary_hash.c",
                        "enc/encode.c",
                        "enc/encoder_dict.c",
                        "enc/entropy_encode.c",
                        "enc/fast_log.c",
                        "enc/histogram.c",
                        "enc/literal_cost.c",
                        "enc/memory.c",
                        "enc/metablock.c",
                        "enc/static_dict.c",
                        "enc/static_dict_lut.c",
                        "enc/static_init_enc.c",
                        "enc/utf8_util.c",
                    ],
                    defines: &["BROTLI_BUILD_PORTABLE"],
                    includes: &["include"],
                    moved: &[],
                }),
                starts: &[
                    "BrotliEncoderCreateInstance",
                    "BrotliEncoderCompressStream",
                    "BrotliEncoderHasMoreOutput",
                    "BrotliEncoderDestroyInstance",
                ],
                others: &["malloc", "free", "exit", "log2", "memchr", "memcmp"],
                followed: &[],
            },
            zstandard("third_party/zstd/lib"),
        ],
        of_a_standard: &[
            "third_party/rust/zlib-rs/src/adler32",
            "third_party/rust/zlib-rs/src/crc32",
            "modules/brotli/common/",
            "third_party/zstd/",
        ],
        closed: &[
            (
                OF_ANOTHER_LEVEL,
                &[
                    "third_party/rust/zlib-rs/src/deflate/algorithm/fast.rs",
                    "third_party/rust/zlib-rs/src/deflate/algorithm/quick.rs",
                    "third_party/rust/zlib-rs/src/deflate/algorithm/slow.rs",
                    "third_party/rust/zlib-rs/src/deflate/algorithm/stored.rs",
                    "RollHashCalc::hash_calc",
                    "RollHashCalc::update_hash",
                    "RollHashCalc::quick_insert_string",
                    "RollHashCalc::insert_string",
                    // The level 9 has another hash, those above 6 another search, and those below 5 end it early.
                    "State::update_hash",
                    "break_matching",
                    "EARLY_EXIT_TRIGGER_LEVEL",
                ],
            ),
            (
                OF_A_STRATEGY,
                &[
                    "third_party/rust/zlib-rs/src/deflate/algorithm/huff.rs",
                    "third_party/rust/zlib-rs/src/deflate/algorithm/rle.rs",
                ],
            ),
            (
                OF_ANOTHER_QUALITY,
                &[
                    "modules/brotli/enc/compress_fragment.c",
                    "modules/brotli/enc/compress_fragment_two_pass.c",
                    "modules/brotli/enc/hash_composite_inc.h",
                    "modules/brotli/enc/hash_forgetful_chain_inc.h",
                    "modules/brotli/enc/hash_longest_match_inc.h",
                    "modules/brotli/enc/hash_longest_match_quickly_inc.h",
                    "modules/brotli/enc/hash_longest_match_simd_inc.h",
                    "modules/brotli/enc/hash_longest_match_simd_opt_inc.h",
                    "modules/brotli/enc/hash_longest_match64_inc.h",
                    "modules/brotli/enc/hash_longest_match64_simd_inc.h",
                    "modules/brotli/enc/hash_rolling_inc.h",
                    "BrotliEncoderCompressStreamFast",
                    "GetHashTable",
                    "BrotliCreateBackwardReferences",
                    "BrotliCreateZopfliBackwardReferences",
                    "BrotliBuildMetaBlockGreedy",
                    "BrotliStoreMetaBlockFast",
                    "BrotliStoreMetaBlockTrivial",
                    "DecideOverLiteralContextModeling",
                    "StoreTrivialContextMap",
                    "InitCommandPrefixCodes",
                    "ShouldUseSimdHasher",
                    "BROTLI_DEFAULT_SIMD_HASHER",
                    "FOR_GENERIC_HASHERS",
                    "MAX_ZOPFLI_LEN_QUALITY_10",
                    "kCompressFragmentTwoPassBlockSize",
                    "kStaticDictionaryHashWords",
                    "kStaticDictionaryHashLengths",
                    "BROTLI_ENC_NUM_HASH_BUCKETS",
                    "MAX_NUM_DELAYED_SYMBOLS",
                    "BROTLI_MAX_STATIC_CONTEXTS",
                    // Qualities of which the one that there is is none, and those from which on it is.
                    "FAST_ONE_PASS_COMPRESSION_QUALITY",
                    "FAST_TWO_PASS_COMPRESSION_QUALITY",
                    "ZOPFLIFICATION_QUALITY",
                    "MAX_QUALITY_FOR_STATIC_ENTROPY_CODES",
                    "MIN_QUALITY_FOR_BLOCK_SPLIT",
                    "MIN_QUALITY_FOR_NONZERO_DISTANCE_PARAMS",
                    // Only the quality 4 and those below 10 ask how long the input is.
                    "UpdateSizeHint",
                ],
            ),
            (OF_A_FLUSH, &["BitWriter::align", "InjectBytePaddingBlock", "ProcessMetadata"]),
            (OF_A_HEADER, &["gz_header::flags", "flush_bytes"]),
            (
                OF_A_DICTIONARY,
                &[
                    "DestroyPreparedDictionary",
                    "MergeMatches",
                    "FindAllCompoundDictionaryMatches",
                    "LookupAllCompoundDictionaryMatches",
                    "kSharedDictionaryMagic",
                    "BrotliTrieInit",
                ],
            ),
            (
                OF_BASE64,
                &[
                    "AppendBase64Histogram",
                    "ForceBase64LiteralSplits",
                    "MapBase64RegionsToLiteralPositions",
                    "BROTLI_DEFAULT_MAX_BASE64_REGIONS",
                    "BROTLI_DEFAULT_MIN_BASE64_REGION_LEN",
                    "BROTLI_DEFAULT_BASE64_MODE",
                    "kIsBase64",
                ],
            ),
            (
                MEMORY,
                &[
                    "BrotliCompressionStreamAlgorithms::BrotliDeleter::operator()",
                    "BrotliDecompressionStreamAlgorithms::BrotliDeleter::operator()",
                    "ZLibCompressionStreamAlgorithms::~ZLibCompressionStreamAlgorithms",
                    "ZLibDecompressionStreamAlgorithms::~ZLibDecompressionStreamAlgorithms",
                    "ZstdDecompressionStreamAlgorithms::~ZstdDecompressionStreamAlgorithms",
                    "third_party/rust/zlib-rs/src/allocate.rs",
                    "z_stream::configure_allocator",
                    "z_stream::configure_default_rust_allocator",
                    "third_party/rust/zlib-rs/src/weak_slice.rs",
                    // How large the window is, `lm_init` says too, and `fill_window` goes by that.
                    "third_party/rust/zlib-rs/src/deflate/window.rs",
                    "DeflateStream::from_stream_mut",
                    "DeflateStream::as_z_stream_mut",
                    "DeflateAllocOffsets::new",
                    "Pending::remaining",
                    // It stands in the memory of a tree until that has its description.
                    "StaticTreeDesc::EMPTY",
                    "end",
                    "modules/brotli/enc/memory.c",
                    "modules/brotli/enc/memory.h",
                    "CleanupZopfliCostModel",
                    "DestroyMetaBlockSplit",
                    "HasherSize",
                    // The input is all there in Lean. How much of it the ring has shows in `RingBufferWrite`.
                    "RingBufferInit",
                    "RingBufferInitBuffer",
                    "RingBufferWriteTail",
                    "BrotliWriteBitsPrepareStorage",
                    "MAX_HUFFMAN_TREE_SIZE",
                    "CLUSTERS_PER_BATCH",
                    "BrotliDestroyBlockSplit",
                    "CleanupBlockEncoder",
                    "GetBrotliStorage",
                    "BrotliEncoderCleanupParams",
                    "BrotliEncoderCleanupState",
                    "BrotliEncoderDestroyInstance",
                    "BrotliTrieFree",
                    "BrotliDestroyEncoderDictionary",
                    "BrotliCleanupSharedEncoderDictionary",
                ],
            ),
            (
                A_PROCESSOR,
                &[
                    "third_party/rust/zlib-rs/src/cpu_features.rs",
                    "first_chunk",
                    "rust::compare256",
                    "avx2::compare256",
                    "rust::slide_hash_chain",
                    "avx2::slide_hash_chain",
                ],
            ),
            (
                THE_STREAMS,
                &[
                    "CompressionStream::CompressionStream",
                    "CompressionStream::GetParentObject",
                    "CompressionStream::WrapObject",
                    "CompressionStream::Readable",
                    "CompressionStream::Writable",
                    "DecompressionStream::DecompressionStream",
                    "DecompressionStream::GetParentObject",
                    "DecompressionStream::WrapObject",
                    "DecompressionStream::Readable",
                    "DecompressionStream::Writable",
                ],
            ),
            (
                FOR_DEBUGGING,
                &[
                    "BitWriter::send_bits_trace",
                    "BitWriter::cmpr_bits_add",
                    "BitWriter::cmpr_bits_align",
                    "BitWriter::sent_bits_add",
                    "BitWriter::sent_bits_align",
                    "BROTLI_ENCODER_ON_START",
                ],
            ),
            (ITS_OWN_WORDS, &["third_party/rust/zlib-rs/src/lib.rs"]),
            (
                OF_AN_ERROR,
                &[
                    "MAX_MEM_LEVEL",
                    // What the parameters are held to, which the default ones keep to.
                    "BROTLI_MIN_QUALITY",
                    "BROTLI_MAX_QUALITY",
                    "BROTLI_MIN_WINDOW_BITS",
                    "BROTLI_MAX_WINDOW_BITS",
                    "BROTLI_LARGE_MAX_WINDOW_BITS",
                    "BROTLI_MIN_INPUT_BLOCK_BITS",
                    "BROTLI_MAX_INPUT_BLOCK_BITS",
                ],
            ),
            // `total_out` is a null pointer, and the mode for anything does what no mode does.
            (NOBODY_ASKS, &["State::detect_data_type", "Z_UNKNOWN", "SetTotalOut", "BROTLI_DEFAULT_MODE"]),
            AN_ORDER,
            // `DecompressionStream::Constructor` makes one for `zstd` only for these, or with a setting that is off (`Compression.Encoders.Firefox.lookup`).
            (
                OF_FIREFOX_ITSELF,
                &[
                    "ZstdDecompressionStreamAlgorithms::Create",
                    "ZstdDecompressionStreamAlgorithms::Init",
                    "ZstdDecompressionStreamAlgorithms::Decompress",
                ],
            ),
            (
                A_NAME,
                &[
                    "FN",
                    "HASHER",
                    "HistogramType",
                    "DataType",
                    "HashToBinaryTree",
                    "BrotliEncoderState",
                    "BROTLI_BOOL",
                    "BROTLI_TRUE",
                    "BROTLI_FALSE",
                    "TO_BROTLI_BOOL",
                    "BROTLI_UINT32_MAX",
                    "BROTLI_MAKE_UINT64_T",
                    "EXPAND_CAT",
                    "CODE",
                    // Each calls a function of every kind of hasher.
                    "FOR_ALL_HASHERS",
                    "INITIALIZE_",
                    "PREPARE_",
                    "INIT_",
                    "BrotliEncoderEnsureStaticInit",
                ],
            ),
        ],
    },
    Text {
        name: "chromium-zstd",
        own: &[],
        used: &[zstandard("lib")],
        of_a_standard: &["lib/"],
        closed: &[AN_ORDER],
    },
];

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 062 FR17, DEC-8, spec 004 FR25: what does not count has a reason that `cargo xtask coverage` knows: a decision, a text that has it, or that no browser comes to it.
    #[test]
    fn what_does_not_count_has_a_reason() {
        for text in TEXTS {
            for (why, names) in text.closed {
                assert!(units::scope::is_a_reason(why), "{why}");
                assert!(!names.is_empty(), "{why}");
            }
        }
    }
}
