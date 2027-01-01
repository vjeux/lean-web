# Copyright and license of what is taken from ICU

The 78 years of `Persian.later` in `lean/EcmaEngine/Calendars/Persian.lean`, in which the leap year of the Persian calendar comes one year later than by the
rule of 33 years, are taken from [ICU](https://github.com/unicode-org/icu) 79.1, `icu4c/source/i18n/persncal.cpp` (`nonLeapYears`).

The names of locales in `lean/Intl/Data/Gen/Icu.lean`, which ICU takes from Unicode's locale data, are taken from `tools/cldr/cldr-to-icu/config.xml` of ICU 78.3 and 79.1. The old codes there are the tables of `icu4c/source/common/uloc.cpp`, `icu4c/source/common/uloc_tag.cpp` and `icu4c/source/data/misc/langInfo.txt` of the same versions.

The time zones in `lean/Intl/Zones/Gen/Icu.lean` are taken from `icu4c/source/tools/tzcode/icuzones` of ICU 78.3, and the names, regions, groups and standard offsets of time zones in `lean/Intl/Zones/Gen/Icu2025c.lean`, `Icu2026e.lean` and
`Icu2026f.lean` beside it from `timezoneTypes.txt`, `metaZones.txt` and `zoneinfo64.txt` of [icu-data](https://github.com/unicode-org/icu-data), the updates of ICU's data for these versions of the time zone database.

The currencies in `lean/Intl/Data/Gen/Icu.lean` are taken from the table in `icu4c/source/common/ucurr.cpp` of ICU 78.3 and 79.1.

These modules were written with source files of ICU 78.3 at hand and follow them in part: `lean/Intl/Names/Display.lean` follows `icu4c/source/common/locdspnm.cpp` for the variants of a language, `lean/Intl/Locale/Codes.lean` follows `icu4c/source/common/uloc.cpp` and `icu4c/source/common/uloc_tag.cpp`, `ByIcu.lean` and `Formatter.lean` in
`lean/Intl/Zones/` follow `icu4c/source/i18n/zonemeta.cpp`, and `Names.lean` there follows `icu4c/source/i18n/tzgnames.cpp`.

They are under the license below, and not under the MIT license of the rest of the repository.

UNICODE LICENSE V3

COPYRIGHT AND PERMISSION NOTICE

Copyright © 1991-2026 Unicode, Inc.

NOTICE TO USER: Carefully read the following legal agreement. BY DOWNLOADING, INSTALLING, COPYING OR OTHERWISE USING DATA FILES,
AND/OR SOFTWARE, YOU UNEQUIVOCALLY ACCEPT, AND AGREE TO BE BOUND BY, ALL OF THE TERMS AND CONDITIONS OF THIS AGREEMENT. IF YOU DO
NOT AGREE, DO NOT DOWNLOAD, INSTALL, COPY, DISTRIBUTE OR USE THE DATA FILES OR SOFTWARE.

Permission is hereby granted, free of charge, to any person obtaining a copy of data files and any associated documentation (the
"Data Files") or software and any associated documentation (the "Software") to deal in the Data Files or Software without
restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, and/or sell copies of the
Data Files or Software, and to permit persons to whom the Data Files or Software are furnished to do so, provided that either (a)
this copyright and permission notice appear with all copies of the Data Files or Software, or (b) this copyright and permission
notice appear in associated Documentation.

THE DATA FILES AND SOFTWARE ARE PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO
THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT OF THIRD PARTY RIGHTS.

IN NO EVENT SHALL THE COPYRIGHT HOLDER OR HOLDERS INCLUDED IN THIS NOTICE BE LIABLE FOR ANY CLAIM, OR ANY SPECIAL INDIRECT OR
CONSEQUENTIAL DAMAGES, OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT,
NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THE DATA FILES OR SOFTWARE.

Except as contained in this notice, the name of a copyright holder shall not be used in advertising or otherwise to promote the
sale, use or other dealings in these Data Files or Software without prior written authorization of the copyright holder.

The headers of `uloc.cpp`, `uloc_tag.cpp`, `zonemeta.cpp` and `tzgnames.cpp` name International Business Machines Corporation and others, too, for years up to 2016. ICU's `LICENSE` has this notice for them:

ICU License - ICU 1.8.1 to ICU 57.1

COPYRIGHT AND PERMISSION NOTICE

Copyright (c) 1995-2016 International Business Machines Corporation and others
All rights reserved.

Permission is hereby granted, free of charge, to any person obtaining
a copy of this software and associated documentation files (the
"Software"), to deal in the Software without restriction, including
without limitation the rights to use, copy, modify, merge, publish,
distribute, and/or sell copies of the Software, and to permit persons
to whom the Software is furnished to do so, provided that the above
copyright notice(s) and this permission notice appear in all copies of
the Software and that both the above copyright notice(s) and this
permission notice appear in supporting documentation.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND,
EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF
MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT
OF THIRD PARTY RIGHTS. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR
HOLDERS INCLUDED IN THIS NOTICE BE LIABLE FOR ANY CLAIM, OR ANY
SPECIAL INDIRECT OR CONSEQUENTIAL DAMAGES, OR ANY DAMAGES WHATSOEVER
RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF
CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN
CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.

Except as contained in this notice, the name of a copyright holder
shall not be used in advertising or otherwise to promote the sale, use
or other dealings in this Software without prior written authorization
of the copyright holder.

All trademarks and registered trademarks mentioned herein are the
property of their respective owners.
