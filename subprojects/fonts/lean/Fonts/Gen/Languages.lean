/-! # The codes of languages

Written by `fonts-tables gen` from Unicode's locale data (`supplementalMetadata.xml` and `likelySubtags.xml`), and not by hand. -/

namespace Fonts.Languages

/-- The languages that have a code of three letters and one of two. -/
def threeLetters : List (String × String) :=
  [("aar", "aa"), ("abk", "ab"), ("ave", "ae"), ("afr", "af"), ("aka", "ak"), ("amh", "am"), ("arg", "an"), ("ara", "ar"), ("asm", "as"),
  ("ava", "av"), ("aym", "ay"), ("aze", "az"), ("bak", "ba"), ("bel", "be"), ("bul", "bg"), ("bis", "bi"), ("bam", "bm"), ("ben", "bn"),
  ("bod", "bo"), ("bre", "br"), ("bos", "bs"), ("cat", "ca"), ("che", "ce"), ("cha", "ch"), ("cos", "co"), ("cre", "cr"), ("ces", "cs"),
  ("chu", "cu"), ("chv", "cv"), ("cym", "cy"), ("dan", "da"), ("deu", "de"), ("div", "dv"), ("dzo", "dz"), ("ewe", "ee"), ("ell", "el"),
  ("eng", "en"), ("epo", "eo"), ("spa", "es"), ("est", "et"), ("eus", "eu"), ("fas", "fa"), ("ful", "ff"), ("fin", "fi"), ("fij", "fj"),
  ("fao", "fo"), ("fra", "fr"), ("fry", "fy"), ("gle", "ga"), ("gla", "gd"), ("glg", "gl"), ("grn", "gn"), ("guj", "gu"), ("glv", "gv"),
  ("hau", "ha"), ("heb", "he"), ("hin", "hi"), ("hmo", "ho"), ("hrv", "hr"), ("hat", "ht"), ("hun", "hu"), ("hye", "hy"), ("her", "hz"),
  ("ina", "ia"), ("ind", "id"), ("ile", "ie"), ("ibo", "ig"), ("iii", "ii"), ("ipk", "ik"), ("ido", "io"), ("isl", "is"), ("ita", "it"),
  ("iku", "iu"), ("jpn", "ja"), ("jav", "jv"), ("kat", "ka"), ("kon", "kg"), ("kik", "ki"), ("kua", "kj"), ("kaz", "kk"), ("kal", "kl"),
  ("khm", "km"), ("kan", "kn"), ("kor", "ko"), ("kau", "kr"), ("kas", "ks"), ("kur", "ku"), ("kom", "kv"), ("cor", "kw"), ("kir", "ky"),
  ("lat", "la"), ("ltz", "lb"), ("lug", "lg"), ("lim", "li"), ("lin", "ln"), ("lao", "lo"), ("lit", "lt"), ("lub", "lu"), ("lav", "lv"),
  ("mlg", "mg"), ("mah", "mh"), ("mri", "mi"), ("mkd", "mk"), ("mal", "ml"), ("mon", "mn"), ("mar", "mr"), ("msa", "ms"), ("mlt", "mt"),
  ("mya", "my"), ("nau", "na"), ("nob", "nb"), ("nde", "nd"), ("nep", "ne"), ("ndo", "ng"), ("nld", "nl"), ("nno", "nn"), ("nor", "no"),
  ("nbl", "nr"), ("nav", "nv"), ("nya", "ny"), ("oci", "oc"), ("oji", "oj"), ("orm", "om"), ("ori", "or"), ("oss", "os"), ("pan", "pa"),
  ("pli", "pi"), ("pol", "pl"), ("pus", "ps"), ("por", "pt"), ("que", "qu"), ("roh", "rm"), ("run", "rn"), ("ron", "ro"), ("rus", "ru"),
  ("kin", "rw"), ("san", "sa"), ("srd", "sc"), ("snd", "sd"), ("sme", "se"), ("sag", "sg"), ("sin", "si"), ("slk", "sk"), ("slv", "sl"),
  ("smo", "sm"), ("sna", "sn"), ("som", "so"), ("sqi", "sq"), ("srp", "sr"), ("ssw", "ss"), ("sot", "st"), ("sun", "su"), ("swe", "sv"),
  ("swa", "sw"), ("tam", "ta"), ("tel", "te"), ("tgk", "tg"), ("tha", "th"), ("tir", "ti"), ("tuk", "tk"), ("tsn", "tn"), ("ton", "to"),
  ("tur", "tr"), ("tso", "ts"), ("tat", "tt"), ("tah", "ty"), ("uig", "ug"), ("ukr", "uk"), ("urd", "ur"), ("uzb", "uz"), ("ven", "ve"),
  ("vie", "vi"), ("vol", "vo"), ("wln", "wa"), ("wol", "wo"), ("xho", "xh"), ("yid", "yi"), ("yor", "yo"), ("zha", "za"), ("zho", "zh"),
  ("zul", "zu")]

/-- Codes that stand for another language: old ones, and those of a language in a group that has a code itself. -/
def others : List (String × String) :=
  [("in", "id"), ("iw", "he"), ("ji", "yi"), ("jw", "jv"), ("mo", "ro"), ("scc", "sr"), ("scr", "hr"), ("aam", "aas"), ("adp", "dz"),
  ("aue", "ktz"), ("ayx", "nun"), ("bgm", "bcg"), ("bjd", "drl"), ("ccq", "rki"), ("cjr", "mom"), ("cka", "cmr"), ("cmk", "xch"),
  ("coy", "pij"), ("cqu", "quh"), ("drh", "mn"), ("drw", "fa"), ("gav", "dev"), ("gfx", "vaj"), ("ggn", "gvr"), ("gti", "nyc"),
  ("guv", "duz"), ("hrr", "jal"), ("ibi", "opa"), ("ilw", "gal"), ("jeg", "oyb"), ("kgc", "tdf"), ("kgh", "kml"), ("koj", "kwv"),
  ("krm", "bmf"), ("ktr", "dtp"), ("kvs", "gdj"), ("kwq", "yam"), ("kxe", "tvd"), ("kzj", "dtp"), ("kzt", "dtp"), ("lii", "raq"),
  ("lmm", "rmx"), ("meg", "cir"), ("mst", "mry"), ("mwj", "vaj"), ("myt", "mry"), ("nad", "xny"), ("ncp", "kdz"), ("nnx", "ngv"),
  ("nts", "pij"), ("oun", "vaj"), ("pcr", "adx"), ("pmc", "huw"), ("pmu", "phr"), ("ppa", "bfy"), ("ppr", "lcq"), ("pry", "prt"),
  ("puz", "pub"), ("sca", "hle"), ("skk", "oyb"), ("tdu", "dtp"), ("thc", "tpo"), ("thx", "oyb"), ("tie", "ras"), ("tkk", "twm"),
  ("tlw", "weo"), ("tmp", "tyj"), ("tne", "kak"), ("tnf", "fa"), ("tsf", "taj"), ("uok", "ema"), ("xba", "cax"), ("xia", "acn"),
  ("xkh", "waw"), ("xsj", "suj"), ("ybd", "rki"), ("yma", "lrr"), ("ymt", "mtm"), ("yos", "zom"), ("yuu", "yug"), ("yol", "enm"),
  ("asd", "snz"), ("dit", "dif"), ("llo", "ngt"), ("myd", "aog"), ("nns", "nbr"), ("agp", "apf"), ("ais", "ami"), ("ajt", "aeb"),
  ("baz", "nvo"), ("bhk", "fbl"), ("bic", "bir"), ("bjq", "bzc"), ("bkb", "ebk"), ("blg", "iba"), ("btb", "beb"), ("daf", "dnj"),
  ("dap", "njz"), ("djl", "dze"), ("dkl", "aqd"), ("drr", "kzk"), ("dud", "uth"), ("duj", "dwu"), ("dwl", "dbt"), ("elp", "amq"),
  ("gbc", "wny"), ("ggo", "esg"), ("ggr", "gtu"), ("gio", "aou"), ("gli", "kzk"), ("ill", "ilm"), ("izi", "eza"), ("jar", "jgk"),
  ("kdv", "zkd"), ("kgd", "ncq"), ("kpp", "jkm"), ("kxl", "kru"), ("kzh", "dgl"), ("lak", "ksp"), ("leg", "enl"), ("mgx", "jbk"),
  ("mnt", "wnn"), ("mof", "xnt"), ("mrd", "mgp"), ("mwd", "dmw"), ("nbf", "nru"), ("nbx", "gll"), ("nln", "azd"), ("nlr", "nrk"),
  ("noo", "dtd"), ("nxu", "bpp"), ("pat", "kxr"), ("rmr", "emx"), ("sap", "aqt"), ("sgl", "isk"), ("shl", "mrh"), ("smd", "kmb"),
  ("snb", "iba"), ("sul", "sgd"), ("sum", "ulw"), ("tgg", "bjp"), ("thw", "ola"), ("tid", "itd"), ("unp", "wro"), ("wgw", "wgb"),
  ("wit", "nol"), ("wiw", "nwo"), ("xrq", "dmw"), ("yen", "ynq"), ("yiy", "yrm"), ("zir", "scv"), ("sh", "sr"), ("cnr", "sr"),
  ("tl", "fil"), ("aju", "jrb"), ("als", "sq"), ("arb", "ar"), ("ayr", "ay"), ("azj", "az"), ("bcc", "bal"), ("bcl", "bik"),
  ("bxk", "luy"), ("bxr", "bua"), ("cld", "syr"), ("cmn", "zh"), ("cwd", "cr"), ("dgo", "doi"), ("dhd", "mwr"), ("dik", "din"),
  ("diq", "zza"), ("lbk", "bnc"), ("ekk", "et"), ("emk", "man"), ("esk", "ik"), ("fuc", "ff"), ("gaz", "om"), ("gbo", "grb"),
  ("gno", "gon"), ("gom", "kok"), ("gug", "gn"), ("gya", "gba"), ("hdn", "hai"), ("hea", "hmn"), ("ike", "iu"), ("kmr", "ku"),
  ("knc", "kr"), ("kng", "kg"), ("kpv", "kv"), ("lvs", "lv"), ("mhr", "chm"), ("mup", "raj"), ("khk", "mn"), ("npi", "ne"), ("ojg", "oj"),
  ("ory", "or"), ("pbu", "ps"), ("pes", "fa"), ("plt", "mg"), ("pnb", "lah"), ("quz", "qu"), ("rmy", "rom"), ("spy", "kln"),
  ("src", "sc"), ("swh", "sw"), ("ttq", "tmh"), ("tw", "ak"), ("umu", "del"), ("uzn", "uz"), ("xpe", "kpe"), ("xsl", "den"),
  ("ydd", "yi"), ("zai", "zap"), ("zsm", "ms"), ("zyb", "za"), ("him", "srx"), ("bh", "bho"), ("cls", "sa"), ("nb", "no"), ("sr", "sh"),
  ("prs", "fa"), ("swc", "sw"), ("bih", "bho"), ("mol", "ro"), ("hbs", "sr"), ("tgl", "fil"), ("twi", "ak"), ("ajp", "apc"),
  ("kgm", "plu"), ("nom", "cbr"), ("pmk", "crr"), ("prp", "gu"), ("szd", "umi"), ("tmk", "tdg"), ("tpw", "tpn"), ("xss", "zko"),
  ("zkb", "kjh"), ("dek", "sqm"), ("nte", "eko")]

/-- The script that Chinese is written in, by its language and region. -/
def chinese : List (String × String) :=
  [("cdo", "Hans"), ("cpx", "Hans"), ("gan", "Hans"), ("hak", "Hans"), ("hak_TW", "Hant"), ("hsn", "Hans"), ("lzh", "Hant"),
  ("mnp", "Hans"), ("nan", "Hans"), ("nan_MO", "Hant"), ("nan_TW", "Hant"), ("wuu", "Hans"), ("yue", "Hant"), ("yue_CN", "Hans"),
  ("zh", "Hans"), ("zh_AU", "Hant"), ("zh_BN", "Hant"), ("zh_GB", "Hant"), ("zh_GF", "Hant"), ("zh_HK", "Hant"), ("zh_ID", "Hant"),
  ("zh_MO", "Hant"), ("zh_PA", "Hant"), ("zh_PF", "Hant"), ("zh_PH", "Hant"), ("zh_SR", "Hant"), ("zh_TH", "Hant"), ("zh_TW", "Hant"),
  ("zh_US", "Hant"), ("zh_VN", "Hant"), ("cjy", "Hans"), ("cnp", "Hans"), ("csp", "Hans"), ("czh", "Hans"), ("hnm", "Hans"),
  ("ltc", "Hant"), ("luh", "Hans"), ("sjc", "Hans")]

end Fonts.Languages
