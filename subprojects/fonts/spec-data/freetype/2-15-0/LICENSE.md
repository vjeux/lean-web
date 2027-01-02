# Copyright and license of what follows FreeType

Parts of `subprojects/fonts` follow source files of [FreeType](https://freetype.org) 2.15.0, which Firefox and WebKit for Linux draw text with: the release `VER-2-15-0`, commit `37515cf56ba3349656049edbed89ffc6f6466f2d`, as `external.toml` pins it.

Portions of this software are copyright © 2026 The FreeType Project (https://freetype.org). All rights reserved.

This software is based in part of the work of the FreeType Team.

The changes: what follows these files is written anew in Lean, with names and words of its own, beside what the standards say. No source file of FreeType is in this repository.

## Which parts follow which files

Nobody noted the lines. So the last column says how it is known: a comment of the module names the file; a commit does; who wrote it read the file then, and no commit says so; or none of these, and it is inferred from what the module does.

| Part of `subprojects/fonts/` | Files of FreeType | How it is known |
|---|---|---|
| `lean/Pdf/Graphics/FontInViewers.lean` of `subprojects/pdf/`: ten names of glyphs that stand for another character, too | `src/psnames/psmodule.c` | named in the module |
| `lean/Fonts/Cff/Scaled.lean`: how the numbers of a FontMatrix are scaled, step by step | `src/cff/cffparse.c`, `src/cff/cffobjs.c`, `src/cff/cffgload.c`, `src/base/ftcalc.c` | named in the module |
| In parts, what is rounded between a table and a point: `lean/Fonts/Outline.lean`, `Glyph.lean`, `Variations/Region.lean`, `Variations/Store.lean`, `TrueType/Exact.lean`, `Cff/Charstring.lean`, `Cff/Table.lean`, `Run/Glyphs.lean` | `src/truetype/ttgload.c`, `src/truetype/ttgxvar.c`, `src/cff/cffload.c`, `src/psaux/psintrp.c` | recorded in commit c33ebd11, which names these files and changed these modules, and does not say which has what of which |
| In parts, the lines of a font and the top of a glyph: `lean/Fonts/Metrics.lean`, `Glyph.lean`, `TrueType/Exact.lean` | `include/freetype/freetype.h`, `src/base/ftobjs.c`, `src/sfnt/sfobjs.c`, `src/truetype/ttgxvar.c`, `src/truetype/ttgload.c` | recorded in commit b7b66492 |
| `Font.hasBitmapsAlone` in `lean/Fonts/Metrics.lean` | `src/sfnt/ttsbit.c`, `src/sfnt/ttload.c`, besides `src/sfnt/sfobjs.c` | read on Jan 1 2027 by who wrote it; no commit names the first two |
| `lean/Fonts/Interpreter/Engine/Run.lean`, `Points.lean`, `Numbers.lean` and `Fit.lean`, with the fields for them in `lean/Fonts/Interpreter/State.lean` | `src/truetype/ttinterp.c`, `src/truetype/ttgload.c`, `src/truetype/ttobjs.c`, `src/base/ftcalc.c` | inferred |
| `lean/Fonts/Cordic.lean` | `src/base/fttrigon.c` | inferred |
| `crates/fonts-check/src/png_stand_in.h`: the calls that it answers | `src/sfnt/pngshim.c` | inferred; the file says that it has what FreeType asks of libpng |

`lean/Fonts/Variations/Space.lean` says how FreeType rounds a place, and nothing records whether that was read or asked. `docs/disagreements.md` and `docs/open-points.md` say in our words what FreeType does; "read" stands where that is from its source.

## Copyright notices of these files

Copyright (C) 1996-2026 by David Turner, Robert Wilhelm, and Werner Lemberg: `freetype.h`, `ftobjs.c`, `ftcalc.c`, `sfobjs.c`, `ttload.c`, `ttinterp.c`, `ttgload.c`, `ttobjs.c`, `cffparse.c`, `cffobjs.c`, `cffgload.c`, `cffload.c`.

Copyright (C) 2001-2026 by David Turner, Robert Wilhelm, and Werner Lemberg: `fttrigon.c`.

Copyright (C) 2004-2026 by David Turner, Robert Wilhelm, Werner Lemberg, and George Williams: `ttgxvar.c`.

Copyright (C) 2005-2026 by David Turner, Robert Wilhelm, and Werner Lemberg. Copyright 2013 by Google, Inc. Google Author(s): Behdad Esfahbod: `ttsbit.c`.

Copyright (C) 2013-2026 by Google, Inc. Written by Stuart Gill and Behdad Esfahbod: `pngshim.c`.

`psintrp.c` begins with this:

```
/****************************************************************************
 *
 * psintrp.c
 *
 *   Adobe's CFF Interpreter (body).
 *
 * Copyright 2007-2014 Adobe Systems Incorporated.
 *
 * This software, and all works of authorship, whether in source or
 * object code form as indicated by the copyright notice(s) included
 * herein (collectively, the "Work") is made available, and may only be
 * used, modified, and distributed under the FreeType Project License,
 * LICENSE.TXT.  Additionally, subject to the terms and conditions of the
 * FreeType Project License, each contributor to the Work hereby grants
 * to any individual or legal entity exercising permissions granted by
 * the FreeType Project License and this section (hereafter, "You" or
 * "Your") a perpetual, worldwide, non-exclusive, no-charge,
 * royalty-free, irrevocable (except as stated in this section) patent
 * license to make, have made, use, offer to sell, sell, import, and
 * otherwise transfer the Work, where such license applies only to those
 * patent claims licensable by such contributor that are necessarily
 * infringed by their contribution(s) alone or by combination of their
 * contribution(s) with the Work to which such contribution(s) was
 * submitted.  If You institute patent litigation against any entity
 * (including a cross-claim or counterclaim in a lawsuit) alleging that
 * the Work or a contribution incorporated within the Work constitutes
 * direct or contributory patent infringement, then any patent licenses
 * granted to You under this License for that Work shall terminate as of
 * the date such litigation is filed.
 *
 * By using, modifying, or distributing the Work you indicate that you
 * have read and understood the terms and conditions of the
 * FreeType Project License as well as those provided in this section,
 * and you accept them fully.
 *
 */
```

## The FreeType License

FreeType can be had under this license or under the GNU General Public License, version 2. It is used here under this one, which is also beside this file as `FTL.TXT`, as it came.

```
                    The FreeType Project LICENSE
                    ----------------------------

                            2006-Jan-27

                    Copyright 1996-2002, 2006 by
          David Turner, Robert Wilhelm, and Werner Lemberg



Introduction
============

  The FreeType  Project is distributed in  several archive packages;
  some of them may contain, in addition to the FreeType font engine,
  various tools and  contributions which rely on, or  relate to, the
  FreeType Project.

  This  license applies  to all  files found  in such  packages, and
  which do not  fall under their own explicit  license.  The license
  affects  thus  the  FreeType   font  engine,  the  test  programs,
  documentation and makefiles, at the very least.

  This  license   was  inspired  by  the  BSD,   Artistic,  and  IJG
  (Independent JPEG  Group) licenses, which  all encourage inclusion
  and  use of  free  software in  commercial  and freeware  products
  alike.  As a consequence, its main points are that:

    o We don't promise that this software works. However, we will be
      interested in any kind of bug reports. (`as is' distribution)

    o You can  use this software for whatever you  want, in parts or
      full form, without having to pay us. (`royalty-free' usage)

    o You may not pretend that  you wrote this software.  If you use
      it, or  only parts of it,  in a program,  you must acknowledge
      somewhere  in  your  documentation  that  you  have  used  the
      FreeType code. (`credits')

  We  specifically  permit  and  encourage  the  inclusion  of  this
  software, with  or without modifications,  in commercial products.
  We  disclaim  all warranties  covering  The  FreeType Project  and
  assume no liability related to The FreeType Project.


  Finally,  many  people  asked  us  for  a  preferred  form  for  a
  credit/disclaimer to use in compliance with this license.  We thus
  encourage you to use the following text:

   """
    Portions of this software are copyright © <year> The FreeType
    Project (https://freetype.org).  All rights reserved.
   """

  Please replace <year> with the value from the FreeType version you
  actually use.


Legal Terms
===========

0. Definitions
--------------

  Throughout this license,  the terms `package', `FreeType Project',
  and  `FreeType  archive' refer  to  the  set  of files  originally
  distributed  by the  authors  (David Turner,  Robert Wilhelm,  and
  Werner Lemberg) as the `FreeType Project', be they named as alpha,
  beta or final release.

  `You' refers to  the licensee, or person using  the project, where
  `using' is a generic term including compiling the project's source
  code as  well as linking it  to form a  `program' or `executable'.
  This  program is  referred to  as  `a program  using the  FreeType
  engine'.

  This  license applies  to all  files distributed  in  the original
  FreeType  Project,   including  all  source   code,  binaries  and
  documentation,  unless  otherwise  stated   in  the  file  in  its
  original, unmodified form as  distributed in the original archive.
  If you are  unsure whether or not a particular  file is covered by
  this license, you must contact us to verify this.

  The FreeType  Project is copyright (C) 1996-2000  by David Turner,
  Robert Wilhelm, and Werner Lemberg.  All rights reserved except as
  specified below.

1. No Warranty
--------------

  THE FREETYPE PROJECT  IS PROVIDED `AS IS' WITHOUT  WARRANTY OF ANY
  KIND, EITHER  EXPRESS OR IMPLIED,  INCLUDING, BUT NOT  LIMITED TO,
  WARRANTIES  OF  MERCHANTABILITY   AND  FITNESS  FOR  A  PARTICULAR
  PURPOSE.  IN NO EVENT WILL ANY OF THE AUTHORS OR COPYRIGHT HOLDERS
  BE LIABLE  FOR ANY DAMAGES CAUSED  BY THE USE OR  THE INABILITY TO
  USE, OF THE FREETYPE PROJECT.

2. Redistribution
-----------------

  This  license  grants  a  worldwide, royalty-free,  perpetual  and
  irrevocable right  and license to use,  execute, perform, compile,
  display,  copy,   create  derivative  works   of,  distribute  and
  sublicense the  FreeType Project (in  both source and  object code
  forms)  and  derivative works  thereof  for  any  purpose; and  to
  authorize others  to exercise  some or all  of the  rights granted
  herein, subject to the following conditions:

    o Redistribution of  source code  must retain this  license file
      (`FTL.TXT') unaltered; any  additions, deletions or changes to
      the original  files must be clearly  indicated in accompanying
      documentation.   The  copyright   notices  of  the  unaltered,
      original  files must  be  preserved in  all  copies of  source
      files.

    o Redistribution in binary form must provide a  disclaimer  that
      states  that  the software is based in part of the work of the
      FreeType Team,  in  the  distribution  documentation.  We also
      encourage you to put an URL to the FreeType web page  in  your
      documentation, though this isn't mandatory.

  These conditions  apply to any  software derived from or  based on
  the FreeType Project,  not just the unmodified files.   If you use
  our work, you  must acknowledge us.  However, no  fee need be paid
  to us.

3. Advertising
--------------

  Neither the  FreeType authors and  contributors nor you  shall use
  the name of the  other for commercial, advertising, or promotional
  purposes without specific prior written permission.

  We suggest,  but do not require, that  you use one or  more of the
  following phrases to refer  to this software in your documentation
  or advertising  materials: `FreeType Project',  `FreeType Engine',
  `FreeType library', or `FreeType Distribution'.

  As  you have  not signed  this license,  you are  not  required to
  accept  it.   However,  as  the FreeType  Project  is  copyrighted
  material, only  this license, or  another one contracted  with the
  authors, grants you  the right to use, distribute,  and modify it.
  Therefore,  by  using,  distributing,  or modifying  the  FreeType
  Project, you indicate that you understand and accept all the terms
  of this license.

4. Contacts
-----------

  There are two mailing lists related to FreeType:

    o freetype@nongnu.org

      Discusses general use and applications of FreeType, as well as
      future and  wanted additions to the  library and distribution.
      If  you are looking  for support,  start in  this list  if you
      haven't found anything to help you in the documentation.

    o freetype-devel@nongnu.org

      Discusses bugs,  as well  as engine internals,  design issues,
      specific licenses, porting, etc.

  Our home page can be found at

    https://freetype.org


--- end of FTL.TXT ---
```
