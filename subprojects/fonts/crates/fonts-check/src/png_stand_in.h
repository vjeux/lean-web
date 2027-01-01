/* What FreeType asks of libpng (spec 064 FR5), for `freetype_driver.c`: the header of a picture is read, and in place of its colors each pixel has its number, counted from the one at the top left, in red and green. So
 * FreeType's own code for the pictures of `sbix` and `CBDT` runs without libpng: which picture a glyph has, where it is, and whether it is turned around. */

#ifndef PNG_STAND_IN_H
#define PNG_STAND_IN_H

#include <setjmp.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned char png_byte, *png_bytep;
typedef unsigned int png_uint_32;
typedef size_t png_size_t;
typedef const char *png_const_charp;
typedef void *png_voidp;
typedef struct { size_t rowbytes; } *png_row_infop;
typedef struct png_read *png_structp;
typedef struct { int nothing; } *png_infop;
typedef void (*png_complaint)(png_structp, png_const_charp);
typedef void (*png_reader)(png_structp, png_bytep, png_size_t);

struct png_read {
  jmp_buf jump;
  png_voidp error, io;
  png_complaint fail;
  png_reader read;
  png_uint_32 width, height;
};

#define PNG_LIBPNG_VER 10600
#define PNG_LIBPNG_VER_STRING "stand-in"
#define PNG_SETJMP_SUPPORTED
#define PNG_COLOR_TYPE_GRAY 0
#define PNG_COLOR_TYPE_RGB 2
#define PNG_COLOR_TYPE_PALETTE 3
#define PNG_COLOR_TYPE_GRAY_ALPHA 4
#define PNG_COLOR_TYPE_RGB_ALPHA 6
#define PNG_INTERLACE_NONE 0
#define PNG_INFO_tRNS 0x10
#define PNG_FILLER_AFTER 1

#define png_jmpbuf(png) ((png)->jump)
#define png_get_error_ptr(png) ((png)->error)
#define png_get_io_ptr(png) ((png)->io)
#define png_error(png, why) ((png)->fail((png), (why)))
#define png_get_valid(png, info, what) 0

/* The pixels are as the driver wants them from the start. */
#define png_set_palette_to_rgb(png) ((void)0)
#define png_set_expand_gray_1_2_4_to_8(png) ((void)0)
#define png_set_tRNS_to_alpha(png) ((void)0)
#define png_set_strip_16(png) ((void)0)
#define png_set_packing(png) ((void)0)
#define png_set_gray_to_rgb(png) ((void)0)
#define png_set_interlace_handling(png) ((void)0)
#define png_set_filler(png, filler, where) ((void)0)
#define png_read_update_info(png, info) ((void)0)
#define png_set_read_user_transform_fn(png, change) ((void)(change))
#define png_read_end(png, info) ((void)0)

static png_structp png_create_read_struct(png_const_charp version, png_voidp error, png_complaint fail, png_complaint warn) {
  png_structp png = calloc(1, sizeof *png);
  (void)version;
  (void)warn;
  if (png) {
    png->error = error;
    png->fail = fail;
  }
  return png;
}

static png_infop png_create_info_struct(png_structp png) {
  (void)png;
  return calloc(1, sizeof(int));
}

static void png_destroy_read_struct(png_structp *png, png_infop *info, png_infop *end) {
  (void)end;
  if (info) free(*info);
  free(*png);
}

static void png_set_read_fn(png_structp png, png_voidp io, png_reader read) {
  png->io = io;
  png->read = read;
}

static png_uint_32 png_number(const png_byte *p) { return (png_uint_32)p[0] << 24 | (png_uint_32)p[1] << 16 | (png_uint_32)p[2] << 8 | p[3]; }

static void png_read_info(png_structp png, png_infop info) {
  png_byte head[24];
  (void)info;
  png->read(png, head, sizeof head);
  if (memcmp(head, "\211PNG\r\n\032\n", 8) || memcmp(head + 12, "IHDR", 4)) png_error(png, "no PNG");
  png->width = png_number(head + 16);
  png->height = png_number(head + 20);
}

static void png_get_IHDR(png_structp png, png_infop info, png_uint_32 *width, png_uint_32 *height, int *depth, int *color, int *interlace, int *compression, int *filter) {
  (void)info;
  (void)compression;
  (void)filter;
  *width = png->width;
  *height = png->height;
  *depth = 8;
  *color = PNG_COLOR_TYPE_RGB_ALPHA;
  *interlace = PNG_INTERLACE_NONE;
}

/* Blue, green, red and alpha, as FreeType keeps them. */
static void png_read_image(png_structp png, png_byte **rows) {
  for (png_uint_32 y = 0; y < png->height; y++)
    for (png_uint_32 x = 0; x < png->width; x++) {
      png_uint_32 k = y * png->width + x;
      png_byte *pixel = rows[y] + 4 * x;
      pixel[0] = 0;
      pixel[1] = (png_byte)(k >> 8);
      pixel[2] = (png_byte)k;
      pixel[3] = 255;
    }
}

#endif
