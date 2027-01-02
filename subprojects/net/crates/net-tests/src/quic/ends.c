// Both ends of a connection of OpenSSL's QUIC, as they are in the program of Node, for the script beside this file (spec 069 FR21). No socket is opened: datagrams come and go as
// buffers, the clock is a number, and the random bytes follow from a seed, so that a connection goes the same way each time.
#include <openssl/err.h>
#include <openssl/quic.h>
#include <openssl/rand.h>
#include <openssl/ssl.h>
#include <string.h>

#include "internal/quic_channel.h"
#include "internal/quic_ssl.h"
#include "internal/quic_stream_map.h"
#include <node_api.h>

#define COUNT(a) (sizeof(a) / sizeof((a)[0]))

// ---- the clock, and random bytes

static uint64_t now_ns = 1000000000, seed;

static OSSL_TIME now(void *arg) { return ossl_ticks2time(now_ns); }

static uint64_t next(void) {
  // splitmix64
  uint64_t z = (seed += 0x9e3779b97f4a7c15);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9;
  z = (z ^ (z >> 27)) * 0x94d049bb133111eb;
  return z ^ (z >> 31);
}

static int bytes(unsigned char *to, int n) {
  for (int i = 0; i < n; i++) to[i] = (unsigned char)(next() >> 32);
  return 1;
}

static int status(void) { return 1; }

static RAND_METHOD method = {NULL, bytes, NULL, NULL, bytes, status};

// ---- an end

typedef struct {
  SSL_CTX *ctx;
  SSL *listener, *own;
  BIO *net;
  int is_server;
  unsigned char alpn[64];
  size_t alpn_size;
} End;

// The context has the protocols of the end that was made last with it, for a server has only one.
static int choose(SSL *ssl, const unsigned char **out, unsigned char *size, const unsigned char *in, unsigned int n, void *arg) {
  End *e = arg;
  int found = SSL_select_next_proto((unsigned char **)out, size, e->alpn, (unsigned)e->alpn_size, in, n);
  return found == OPENSSL_NPN_NEGOTIATED ? SSL_TLSEXT_ERR_OK : SSL_TLSEXT_ERR_ALERT_FATAL;
}

// ---- for the script

static napi_value fail(napi_env env, const char *what) {
  char text[400];
  unsigned long code = ERR_peek_last_error();
  snprintf(text, sizeof text, "%s: %s", what, code ? ERR_error_string(code, NULL) : "no error");
  ERR_clear_error();
  napi_throw_error(env, NULL, text);
  return NULL;
}

#define ARGS(n) \
  napi_value a[n]; \
  size_t count = n; \
  napi_get_cb_info(env, info, &count, a, NULL, NULL)

static int64_t number(napi_env env, napi_value v) {
  int64_t n = 0;
  napi_get_value_int64(env, v, &n);
  return n;
}

static void *known(napi_env env, napi_value v) {
  void *own = NULL;
  napi_get_value_external(env, v, &own);
  return own;
}

static size_t text(napi_env env, napi_value v, char *to, size_t room) {
  size_t n = 0;
  napi_get_value_string_utf8(env, v, to, room, &n);
  return n;
}

static napi_value integer(napi_env env, int64_t n) {
  napi_value v;
  napi_create_int64(env, n, &v);
  return v;
}

static napi_value words(napi_env env, const char *own, size_t size) {
  napi_value v;
  napi_create_string_utf8(env, own ? own : "", own ? size : 0, &v);
  return v;
}

static napi_value buffer(napi_env env, const void *own, size_t size) {
  napi_value v;
  napi_create_buffer_copy(env, size, own, NULL, &v);
  return v;
}

static napi_value list(napi_env env, const napi_value *all, size_t n) {
  napi_value v;
  napi_create_array_with_length(env, n, &v);
  for (size_t i = 0; i < n; i++) napi_set_element(env, v, (uint32_t)i, all[i]);
  return v;
}

// start(seed, now)
static napi_value start(napi_env env, napi_callback_info info) {
  ARGS(2);
  seed = (uint64_t)number(env, a[0]);
  now_ns = (uint64_t)number(env, a[1]) * 1000;
  RAND_set_rand_method(&method);
  return NULL;
}

// time(now), in microseconds
static napi_value set_time(napi_env env, napi_callback_info info) {
  ARGS(1);
  now_ns = (uint64_t)number(env, a[0]) * 1000;
  return NULL;
}

static BIO_ADDR *address(int port) {
  BIO_ADDR *own = BIO_ADDR_new();
  struct in_addr to = {htonl(0x7f000001)};
  BIO_ADDR_rawmake(own, AF_INET, &to, sizeof to, htons((uint16_t)port));
  return own;
}

static int identify(SSL_CTX *ctx, napi_env env, napi_value certificate, napi_value key) {
  void *pem;
  size_t size;
  napi_get_buffer_info(env, certificate, &pem, &size);
  BIO *from = BIO_new_mem_buf(pem, (int)size);
  X509 *own = PEM_read_bio_X509(from, NULL, NULL, NULL);
  BIO_free(from);
  napi_get_buffer_info(env, key, &pem, &size);
  from = BIO_new_mem_buf(pem, (int)size);
  EVP_PKEY *secret = PEM_read_bio_PrivateKey(from, NULL, NULL, NULL);
  BIO_free(from);
  int ok = own && secret && SSL_CTX_use_certificate(ctx, own) && SSL_CTX_use_PrivateKey(ctx, secret);
  X509_free(own), EVP_PKEY_free(secret);
  return ok;
}

// make(isServer, protocols, suites, groups, certificate, key, validates, before): `validates` is for a server that wants to see each address first, and `before` is an end whose tickets this one has, or null
static napi_value make(napi_env env, napi_callback_info info) {
  ARGS(8);
  End *e = calloc(1, sizeof *e), *before = known(env, a[7]);
  char own[256];
  void *protocols;
  size_t size;
  e->is_server = (int)number(env, a[0]);
  napi_get_buffer_info(env, a[1], &protocols, &size);
  memcpy(e->alpn, protocols, e->alpn_size = size < sizeof e->alpn ? size : sizeof e->alpn);
  e->ctx = before ? before->ctx : SSL_CTX_new(e->is_server ? OSSL_QUIC_server_method() : OSSL_QUIC_client_method());
  if (!e->ctx) return fail(env, "a context");
  if (before) SSL_CTX_up_ref(e->ctx);
  if (text(env, a[2], own, sizeof own) && !SSL_CTX_set_ciphersuites(e->ctx, own)) return fail(env, "the suites");
  if (text(env, a[3], own, sizeof own) && !SSL_CTX_set1_groups_list(e->ctx, own)) return fail(env, "the groups");
  BIO *near = NULL;
  if (!BIO_new_bio_dgram_pair(&near, 1 << 20, &e->net, 1 << 20)) return fail(env, "a pair");
  // Else nothing goes out that has an address.
  const uint32_t can = BIO_DGRAM_CAP_HANDLES_DST_ADDR | BIO_DGRAM_CAP_PROVIDES_SRC_ADDR | BIO_DGRAM_CAP_HANDLES_SRC_ADDR | BIO_DGRAM_CAP_PROVIDES_DST_ADDR;
  if (!BIO_dgram_set_caps(e->net, can) || !BIO_dgram_set_caps(near, can)) return fail(env, "addresses");
  if (!BIO_dgram_set_local_addr_enable(e->net, 1)) return fail(env, "own addresses");
  int ok;
  if (e->is_server) {
    if (!identify(e->ctx, env, a[4], a[5])) return fail(env, "the certificate");
    SSL_CTX_set_alpn_select_cb(e->ctx, choose, e);
    e->listener = SSL_new_listener(e->ctx, number(env, a[6]) ? 0 : SSL_LISTENER_FLAG_NO_VALIDATE);
    if (!e->listener) return fail(env, "a listener");
    SSL_set_bio(e->listener, near, near);
    ok = ossl_quic_set_override_now_cb(e->listener, now, NULL) && SSL_set_blocking_mode(e->listener, 0) && SSL_listen(e->listener);
  } else {
    BIO_ADDR *peer = address(443);
    SSL_CTX_set_verify(e->ctx, SSL_VERIFY_NONE, NULL);
    e->own = SSL_new(e->ctx);
    if (!e->own) return fail(env, "a client");
    SSL_set_bio(e->own, near, near);
    ok = ossl_quic_set_override_now_cb(e->own, now, NULL) && SSL_set_blocking_mode(e->own, 0) && SSL_set1_initial_peer_addr(e->own, peer) &&
         !SSL_set_alpn_protos(e->own, e->alpn, (unsigned)e->alpn_size) && SSL_set_tlsext_host_name(e->own, "localhost") &&
         SSL_set_default_stream_mode(e->own, SSL_DEFAULT_STREAM_MODE_NONE) && SSL_set_incoming_stream_policy(e->own, SSL_INCOMING_STREAM_POLICY_ACCEPT, 0);
    BIO_ADDR_free(peer);
    SSL_SESSION *session = before && before->own ? SSL_get1_session(before->own) : NULL;
    if (session && SSL_SESSION_is_resumable(session)) {
      // A copy: when the end before is freed, it takes its own session away.
      SSL_SESSION *own = SSL_SESSION_dup(session);
      ok = ok && SSL_set_session(e->own, own);
      SSL_SESSION_free(own);
    }
    SSL_SESSION_free(session);
  }
  if (!ok) return fail(env, "the settings");
  napi_value v;
  napi_create_external(env, e, NULL, NULL, &v);
  return v;
}

// step(end): let it do what it has to do now; 1 when there is a connection
static napi_value step(napi_env env, napi_callback_info info) {
  ARGS(1);
  End *e = known(env, a[0]);
  if (e->is_server) {
    SSL_handle_events(e->listener);
    if (!e->own && (e->own = SSL_accept_connection(e->listener, SSL_ACCEPT_CONNECTION_NO_BLOCK))) {
      SSL_set_default_stream_mode(e->own, SSL_DEFAULT_STREAM_MODE_NONE);
      SSL_set_incoming_stream_policy(e->own, SSL_INCOMING_STREAM_POLICY_ACCEPT, 0);
      SSL_set_blocking_mode(e->own, 0);
    }
    if (e->own) SSL_handle_events(e->own);
  } else {
    // This does nothing any more when the connection is over, and its timers still run.
    if (!SSL_is_init_finished(e->own)) SSL_connect(e->own);
    SSL_handle_events(e->own);
  }
  ERR_clear_error();
  return integer(env, e->own && SSL_is_init_finished(e->own));
}

// put(end, datagram, port): it comes from this port
static napi_value put(napi_env env, napi_callback_info info) {
  ARGS(3);
  void *own;
  size_t size, done = 0;
  napi_get_buffer_info(env, a[1], &own, &size);
  BIO_ADDR *from = address((int)number(env, a[2]));
  BIO_MSG one = {own, size, NULL, from, 0};
  int ok = BIO_sendmmsg(((End *)known(env, a[0]))->net, &one, sizeof one, 1, 0, &done);
  BIO_ADDR_free(from);
  return ok ? integer(env, (int64_t)done) : fail(env, "a datagram");
}

// get(end): the datagrams that it has sent
static napi_value get(napi_env env, napi_callback_info info) {
  ARGS(1);
  End *e = known(env, a[0]);
  napi_value all[512];
  size_t n = 0;
  unsigned char own[65536];
  int size;
  while (n < COUNT(all) && (size = BIO_read(e->net, own, sizeof own)) > 0) all[n++] = buffer(env, own, (size_t)size);
  ERR_clear_error();
  return list(env, all, n);
}

// deadline(end): when it wants to be asked again, in microseconds, or -1
static napi_value deadline(napi_env env, napi_callback_info info) {
  ARGS(1);
  End *e = known(env, a[0]);
  struct timeval left;
  int is_never = 1;
  if (!SSL_get_event_timeout(e->is_server ? e->listener : e->own, &left, &is_never) || is_never) return integer(env, -1);
  return integer(env, (int64_t)(now_ns / 1000) + left.tv_sec * 1000000 + left.tv_usec);
}

// A stream, as something to give to the others, and its number; undefined for none.
static napi_value of_stream(napi_env env, SSL *own) {
  ERR_clear_error();
  if (!own) return NULL;
  // A write takes as much as there is room for, and the rest comes again from another place.
  SSL_set_mode(own, SSL_MODE_ENABLE_PARTIAL_WRITE | SSL_MODE_ACCEPT_MOVING_WRITE_BUFFER);
  napi_value v[2];
  napi_create_external(env, own, NULL, NULL, &v[0]);
  v[1] = integer(env, (int64_t)SSL_get_stream_id(own));
  return list(env, v, 2);
}

// open(end, isUni), and accept(end) for the next stream of the other end
static napi_value open_stream(napi_env env, napi_callback_info info) {
  ARGS(2);
  End *e = known(env, a[0]);
  return of_stream(env, SSL_new_stream(e->own, SSL_STREAM_FLAG_NO_BLOCK | (number(env, a[1]) ? SSL_STREAM_FLAG_UNI : 0)));
}

static napi_value accept_stream(napi_env env, napi_callback_info info) {
  ARGS(1);
  End *e = known(env, a[0]);
  return of_stream(env, e->own ? SSL_accept_stream(e->own, SSL_ACCEPT_STREAM_NO_BLOCK) : NULL);
}

// write(stream, bytes, isEnd): how many it took
static napi_value write_stream(napi_env env, napi_callback_info info) {
  ARGS(3);
  void *own;
  size_t size, n = 0;
  napi_get_buffer_info(env, a[1], &own, &size);
  if (size) SSL_write_ex2(known(env, a[0]), own, size, 0, &n);
  if (n == size && number(env, a[2])) SSL_stream_conclude(known(env, a[0]), 0);
  ERR_clear_error();
  return integer(env, (int64_t)n);
}

// read(stream): what is there
static napi_value read_stream(napi_env env, napi_callback_info info) {
  ARGS(1);
  static unsigned char own[1 << 20];
  size_t n = 0;
  SSL_read_ex(known(env, a[0]), own, sizeof own, &n);
  ERR_clear_error();
  return buffer(env, own, n);
}

// reset(stream, code)
static napi_value reset_stream(napi_env env, napi_callback_info info) {
  ARGS(2);
  SSL_STREAM_RESET_ARGS own = {(uint64_t)number(env, a[1])};
  int ok = SSL_stream_reset(known(env, a[0]), &own, sizeof own);
  ERR_clear_error();
  return integer(env, ok);
}

// drop(stream): nobody reads it any more
static napi_value drop_stream(napi_env env, napi_callback_info info) {
  ARGS(1);
  SSL_free(known(env, a[0]));
  return NULL;
}

// states(stream): that of what comes and that of what goes, each with the code of a reset
static napi_value states(napi_env env, napi_callback_info info) {
  ARGS(1);
  SSL *own = known(env, a[0]);
  uint64_t in = 0, out = 0;
  napi_value v[4];
  v[0] = integer(env, SSL_get_stream_read_state(own));
  v[1] = integer(env, SSL_get_stream_read_error_code(own, &in) == 1 ? (int64_t)in : -1);
  v[2] = integer(env, SSL_get_stream_write_state(own));
  v[3] = integer(env, SSL_get_stream_write_error_code(own, &out) == 1 ? (int64_t)out : -1);
  ERR_clear_error();
  return list(env, v, 4);
}

// close(end, code, reason)
static napi_value close_end(napi_env env, napi_callback_info info) {
  ARGS(3);
  char why[256];
  text(env, a[2], why, sizeof why);
  SSL_SHUTDOWN_EX_ARGS own = {(uint64_t)number(env, a[1]), why};
  int ok = SSL_shutdown_ex(((End *)known(env, a[0]))->own, SSL_SHUTDOWN_FLAG_NO_BLOCK | SSL_SHUTDOWN_FLAG_NO_STREAM_FLUSH, &own, sizeof own);
  ERR_clear_error();
  return integer(env, ok);
}

// more(end): another connection of the same server, as an end for the other functions; undefined for none. It has the datagrams and the time of the first one.
static napi_value more(napi_env env, napi_callback_info info) {
  ARGS(1);
  End *e = known(env, a[0]);
  SSL *own = SSL_accept_connection(e->listener, SSL_ACCEPT_CONNECTION_NO_BLOCK);
  ERR_clear_error();
  if (!own) return NULL;
  SSL_set_default_stream_mode(own, SSL_DEFAULT_STREAM_MODE_NONE);
  SSL_set_incoming_stream_policy(own, SSL_INCOMING_STREAM_POLICY_ACCEPT, 0);
  SSL_set_blocking_mode(own, 0);
  End *other = calloc(1, sizeof *other);
  *other = (End){.ctx = e->ctx, .listener = e->listener, .own = own, .net = e->net, .is_server = 1};
  napi_value v;
  napi_create_external(env, other, NULL, NULL, &v);
  return v;
}

// stop(end, stream's number, code): nothing more of it is wanted, and the other end is told this code
static napi_value stop_stream(napi_env env, napi_callback_info info) {
  ARGS(3);
  QUIC_STREAM_MAP *all = ossl_quic_channel_get_qsm(ossl_quic_conn_get_channel(((End *)known(env, a[0]))->own));
  QUIC_STREAM *own = ossl_quic_stream_map_get_by_id(all, (uint64_t)number(env, a[1]));
  return integer(env, own && ossl_quic_stream_map_stop_sending_recv_part(all, own, (uint64_t)number(env, a[2])));
}

// closed(end): [code, type of the frame, whether this end has said it, whether it is of QUIC and not of the application, reason], or undefined
static napi_value closed(napi_env env, napi_callback_info info) {
  ARGS(1);
  End *e = known(env, a[0]);
  SSL_CONN_CLOSE_INFO own;
  int ok = e->own && SSL_get_conn_close_info(e->own, &own, sizeof own);
  ERR_clear_error();
  if (!ok) return NULL;
  napi_value v[5] = {integer(env, (int64_t)own.error_code), integer(env, (int64_t)own.frame_type), integer(env, (own.flags & SSL_CONN_CLOSE_FLAG_LOCAL) != 0),
                     integer(env, (own.flags & SSL_CONN_CLOSE_FLAG_TRANSPORT) != 0), words(env, own.reason, own.reason_len)};
  return list(env, v, 5);
}

// update(end), ping(end): new keys, and a packet that asks for an acknowledgment
static napi_value update(napi_env env, napi_callback_info info) {
  ARGS(1);
  int ok = SSL_key_update(((End *)known(env, a[0]))->own, SSL_KEY_UPDATE_REQUESTED);
  ERR_clear_error();
  return integer(env, ok);
}

static napi_value ping(napi_env env, napi_callback_info info) {
  ARGS(1);
  return integer(env, ossl_quic_channel_ping(ossl_quic_conn_get_channel(((End *)known(env, a[0]))->own)));
}

// epochs(end): whether the handshake is confirmed, and how often the keys of what goes and of what comes have changed
static napi_value epochs(napi_env env, napi_callback_info info) {
  ARGS(1);
  End *e = known(env, a[0]);
  if (!e->own) return NULL;
  QUIC_CHANNEL *own = ossl_quic_conn_get_channel(e->own);
  napi_value v[3] = {integer(env, ossl_quic_channel_is_handshake_confirmed(own)), integer(env, (int64_t)ossl_quic_channel_get_tx_key_epoch(own)),
                     integer(env, (int64_t)ossl_quic_channel_get_rx_key_epoch(own))};
  return list(env, v, 3);
}

// said(end): the protocol, the suite, the group, and whether it goes on from a session
static napi_value said(napi_env env, napi_callback_info info) {
  ARGS(1);
  End *e = known(env, a[0]);
  if (!e->own) return NULL;
  const unsigned char *protocol;
  unsigned size;
  SSL_get0_alpn_selected(e->own, &protocol, &size);
  napi_value v[4] = {words(env, (const char *)protocol, size), words(env, SSL_get_cipher(e->own), NAPI_AUTO_LENGTH), integer(env, SSL_get_negotiated_group(e->own) & 0xffff),
                     integer(env, SSL_session_reused(e->own))};
  return list(env, v, 4);
}

static napi_value drop(napi_env env, napi_callback_info info) {
  ARGS(1);
  End *e = known(env, a[0]);
  SSL_free(e->own), SSL_free(e->listener), BIO_free(e->net), SSL_CTX_free(e->ctx);
  free(e);
  return NULL;
}

NAPI_MODULE_INIT() {
  static const struct {
    const char *name;
    napi_callback own;
  } all[] = {{"start", start}, {"time", set_time}, {"make", make}, {"step", step}, {"put", put}, {"get", get}, {"deadline", deadline}, {"open", open_stream}, {"accept", accept_stream},
             {"write", write_stream}, {"read", read_stream}, {"reset", reset_stream}, {"drop", drop_stream}, {"states", states}, {"close", close_end}, {"closed", closed}, {"update", update},
             {"ping", ping}, {"more", more}, {"stop", stop_stream}, {"epochs", epochs}, {"said", said}, {"free", drop}};
  for (size_t i = 0; i < COUNT(all); i++) {
    napi_value own;
    napi_create_function(env, all[i].name, NAPI_AUTO_LENGTH, all[i].own, NULL, &own);
    napi_set_named_property(env, exports, all[i].name, own);
  }
  return exports;
}
