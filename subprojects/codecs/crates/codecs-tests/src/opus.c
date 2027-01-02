/* What the program of RFC 6716, with the changes of RFC 8251, says of packets (spec 068 FR19): a line of JSON for each line, a string of JSON that needs no escape. `opus.rs` takes
   the program out of the texts and compiles it with this one, which has `opus_decoder.c` in it, for the parts of that which no other file sees.

   `decode <rate> <channels> <depth> <layout> <packet>…`: what a decoder gives for packets one after the other. The depth is 32 for a `float` and 16 for a whole number. The layout is `-` for
   packets with one stream, or `<streams>,<coupled>,<number>,…`. A packet is hexadecimal digits, `-960` for one that is lost and had so many samples, and `+960:<digits>` for what
   it has of the one before it. `samples` are how many each gives, or the number of what is wrong; `ranges` is the state of the range decoder after each; `sum` is FNV-1a, with 64 bits, of all
   samples.

   `frames <delimited> <packet>`: how a packet is divided, with what its first byte says.

   `read <bytes> <symbol>…` and `write <size> <symbol>…`: what the range decoder reads, and the bytes that the range encoder writes.

   `ilog <number>…`: how many bits each of these has. */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "opus_decoder.c"
#include "entenc.h"
#include "opus_multistream.h"

/* What is between the words of a question, which is a string of JSON. */
#define BETWEEN " \"\n"

static void fail(const char* why) {
  fprintf(stderr, "opus.c: %s\n", why);
  exit(2);
}

static int digit(int c) {
  if (c >= '0' && c <= '9') return c - '0';
  if (c >= 'a' && c <= 'f') return c - 'a' + 10;
  fail("no hexadecimal digit");
  return 0;
}

/* The bytes that digits stand for, behind which nothing can be read. */
static unsigned char* bytes(const char* word, int* size) {
  unsigned char* out;
  int i;
  *size = (int)strlen(word) / 2;
  out = malloc(*size + 1);
  for (i = 0; i < *size; i++) out[i] = (unsigned char)(digit(word[2 * i]) * 16 + digit(word[2 * i + 1]));
  return out;
}

static char* word(void) {
  return strtok(0, BETWEEN);
}

static int number(void) {
  char* own = word();
  if (!own) fail("a number is missing");
  return atoi(own);
}

static void decode(void) {
  int rate = number(), channels = number(), depth = number(), code = 0, count = 0, i, size;
  char* layout = word();
  char* own;
  int streams = 0, coupled = 0, used, is_many = layout && *layout != '-';
  unsigned char mapping[255];
  static float real[5760 * 255];
  static opus_int16 whole[5760 * 255];
  int samples[256];
  opus_uint32 ranges[256];
  unsigned long long sum = 14695981039346656037ull;
  void* st = 0;
  if (!layout) fail("no layout");
  if (is_many) {
    sscanf(layout, "%d,%d%n", &streams, &coupled, &used);
    layout += used;
    for (i = 0; *layout == ',' && i < 255; i++) {
      sscanf(layout, ",%d%n", &size, &used);
      mapping[i] = (unsigned char)size;
      layout += used;
    }
    if (i != channels) fail("a mapping for other channels");
    st = opus_multistream_decoder_create(rate, channels, streams, coupled, mapping, &code);
  } else {
    st = opus_decoder_create(rate, channels, &code);
  }
  if (code != OPUS_OK) {
    printf("{\"error\": \"refused.%d\"}\n", code);
    return;
  }
  while ((own = word())) {
    unsigned char* packet = 0;
    int most = rate * 120 / 1000, is_redundant = *own == '+';
    size = 0;
    if (count == 256) fail("too many packets");
    if (*own == '-' || is_redundant) most = atoi(own + 1);
    if (is_redundant) own = strchr(own, ':') + 1;
    if (*own != '-') packet = bytes(own, &size);
    if (is_many && depth == 32) code = opus_multistream_decode_float(st, packet, size, real, most, is_redundant);
    if (is_many && depth == 16) code = opus_multistream_decode(st, packet, size, whole, most, is_redundant);
    if (!is_many && depth == 32) code = opus_decode_float(st, packet, size, real, most, is_redundant);
    if (!is_many && depth == 16) code = opus_decode(st, packet, size, whole, most, is_redundant);
    for (i = 0; i < code * channels * depth / 8; i++)
      sum = (sum ^ (depth == 32 ? (unsigned char*)real : (unsigned char*)whole)[i]) * 1099511628211ull;
    if (is_many) opus_multistream_decoder_ctl(st, OPUS_GET_FINAL_RANGE(&ranges[count]));
    else opus_decoder_ctl(st, OPUS_GET_FINAL_RANGE(&ranges[count]));
    samples[count++] = code;
    free(packet);
  }
  printf("{\"samples\": [");
  for (i = 0; i < count; i++) printf("%s%d", i ? ", " : "", samples[i]);
  printf("], \"ranges\": [");
  for (i = 0; i < count; i++) printf("%s\"%08x\"", i ? ", " : "", ranges[i]);
  printf("], \"sum\": \"%016llx\"}\n", sum);
  free(st);
}

static void frames(void) {
  int is_delimited = number(), size, count, i, j, used;
  char* own = word();
  unsigned char* packet = bytes(own ? own : "", &size);
  unsigned char toc;
  const unsigned char* all[48];
  short sizes[48];
  count = size < 1 ? OPUS_INVALID_PACKET : opus_packet_parse_impl(packet, size, is_delimited, &toc, all, sizes, &used);
  if (count < 0) {
    printf("{\"error\": \"refused.%d\"}\n", count);
  } else {
    int mode = opus_packet_get_mode(packet);
    printf("{\"mode\": \"%s\", \"bandwidth\": %d, \"samples\": %d, \"channels\": %d, \"used\": %d, \"frames\": [",
           mode == MODE_SILK_ONLY ? "silk" : mode == MODE_HYBRID ? "hybrid" : "celt", opus_packet_get_bandwidth(packet) - OPUS_BANDWIDTH_NARROWBAND,
           opus_packet_get_samples_per_frame(packet, 48000), opus_packet_get_nb_channels(packet), used);
    for (i = 0; i < count; i++) {
      printf(i ? ", \"" : "\"");
      for (j = 0; j < sizes[i]; j++) printf("%02x", all[i][j]);
      printf("\"");
    }
    printf("]}\n");
  }
  free(packet);
}

/* The numbers of a symbol: `icdf:<which>:<bits>:<table with commas>` and the like. */
static int numbers(const char* own, unsigned* out, int most) {
  int count = 0;
  while (*own && count < most) {
    out[count++] = (unsigned)strtoul(own, (char**)&own, 10);
    if (*own) own++;
  }
  return count;
}

static void table(const unsigned* own, int count, unsigned char* out) {
  int i;
  for (i = 0; i < count; i++) out[i] = (unsigned char)own[i];
}

/* How much of a range coder is used, in whole bits and in eighths, and what its range is. */
static void state(ec_ctx* own) {
  printf("\"tell\": %d, \"eighths\": %u, \"range\": \"%08x\", \"wrong\": %d}\n", ec_tell(own), ec_tell_frac(own), own->rng, ec_get_error(own));
}

static void reading(void) {
  int size, count = 0;
  char* own = word();
  unsigned char* data = bytes(own && *own != '-' ? own : "", &size);
  ec_dec dec;
  ec_dec_init(&dec, data, size);
  printf("{\"values\": [");
  while ((own = word())) {
    unsigned n[300], value = 0;
    unsigned char icdf[300];
    char* behind = strchr(own, ':');
    int of = behind ? numbers(behind + 1, n, 300) : 0;
    if (!strncmp(own, "icdf:", 5) && of > 1) {
      table(n + 1, of - 1, icdf);
      value = ec_dec_icdf(&dec, icdf, n[0]);
    } else if (!strncmp(own, "logp:", 5) && of == 1) value = ec_dec_bit_logp(&dec, n[0]);
    else if (!strncmp(own, "uint:", 5) && of == 1) value = ec_dec_uint(&dec, n[0]);
    else if (!strncmp(own, "bits:", 5) && of == 1) value = ec_dec_bits(&dec, n[0]);
    else if (!strncmp(own, "symbol:", 7) && of > 1) {
      /* A symbol by the numbers where each begins, the last of which is the sum: `symbol:0,10,20,30`. */
      int i = 0;
      unsigned at = ec_decode(&dec, n[of - 1]);
      while (at >= n[i + 1]) i++;
      ec_dec_update(&dec, n[i], n[i + 1], n[of - 1]);
      value = i;
    } else if (!strncmp(own, "bin:", 4) && of > 1) {
      int i = 0;
      unsigned at = ec_decode_bin(&dec, n[0]);
      while (at >= n[i + 2]) i++;
      ec_dec_update(&dec, n[i + 1], n[i + 2], 1u << n[0]);
      value = i;
    } else fail("no symbol");
    printf("%s%u", count++ ? ", " : "", value);
  }
  printf("], ");
  state(&dec);
  free(data);
}

static void writing(void) {
  int size = number(), i;
  char* own;
  unsigned char* data = calloc(size + 1, 1);
  ec_enc enc;
  ec_enc_init(&enc, data, size);
  while ((own = word())) {
    unsigned n[300];
    unsigned char icdf[300];
    char* behind = strchr(own, ':');
    int of = behind ? numbers(behind + 1, n, 300) : 0;
    if (!strncmp(own, "icdf:", 5) && of > 2) {
      table(n + 2, of - 2, icdf);
      ec_enc_icdf(&enc, n[0], icdf, n[1]);
    } else if (!strncmp(own, "logp:", 5) && of == 2) ec_enc_bit_logp(&enc, n[0], n[1]);
    else if (!strncmp(own, "uint:", 5) && of == 2) ec_enc_uint(&enc, n[0], n[1]);
    else if (!strncmp(own, "bits:", 5) && of == 2) ec_enc_bits(&enc, n[0], n[1]);
    else if (!strncmp(own, "symbol:", 7) && of == 3) ec_encode(&enc, n[0], n[1], n[2]);
    else if (!strncmp(own, "bin:", 4) && of == 3) ec_encode_bin(&enc, n[0], n[1], n[2]);
    else if (!strncmp(own, "patch:", 6) && of == 2) ec_enc_patch_initial_bits(&enc, n[0], n[1]);
    else if (!strncmp(own, "shrink:", 7) && of == 1) ec_enc_shrink(&enc, n[0]), size = n[0];
    else fail("no symbol");
  }
  printf("{");
  printf("\"before\": {");
  printf("\"tell\": %d, \"eighths\": %u, \"range\": \"%08x\"}, ", ec_tell(&enc), ec_tell_frac(&enc), enc.rng);
  ec_enc_done(&enc);
  printf("\"bytes\": \"");
  for (i = 0; i < size; i++) printf("%02x", data[i]);
  printf("\", ");
  state(&enc);
  free(data);
}

static void logarithms(void) {
  char* own;
  int count = 0;
  printf("{\"ilog\": [");
  while ((own = word())) printf("%s%d", count++ ? ", " : "", (int)EC_ILOG((opus_uint32)strtoul(own, 0, 10)));
  printf("]}\n");
}

int main(void) {
  char* line = 0;
  size_t room = 0;
  while (getline(&line, &room, stdin) > 0) {
    char* what = strtok(line, BETWEEN);
    if (!what) continue;
    if (!strcmp(what, "version")) printf("{\"version\": \"%s\"}\n", OPUS_VERSION);
    else if (!strcmp(what, "decode")) decode();
    else if (!strcmp(what, "frames")) frames();
    else if (!strcmp(what, "read")) reading();
    else if (!strcmp(what, "write")) writing();
    else if (!strcmp(what, "ilog")) logarithms();
    else fail("no question");
    fflush(stdout);
  }
  return 0;
}
