/*
Copyright (c) 2009-2011 by Juliusz Chroboczek

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in
all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT.  IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN
THE SOFTWARE.
*/

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <errno.h>
#include <string.h>
#include <stdarg.h>
#include <unistd.h>
#include <time.h>
#include <fcntl.h>
#include <sys/socket.h>
#include <sys/select.h>
#include <netinet/in.h>
#include <arpa/inet.h>
#include <netdb.h>

#define MAX(x, y) ((x) >= (y) ? (x) : (y))
#define MIN(x, y) ((x) <= (y) ? (x) : (y))

enum { REPLY, PING, FIND_NODE, GET_PEERS, ANNOUNCE_PEER };

#define WANT4 1
#define WANT6 2

#define ID_LEN 20
/* Compact node info, as carried on the wire: id, address, port. */
#define COMPACT4_LEN (ID_LEN + 4 + 2)
#define COMPACT6_LEN (ID_LEN + 16 + 2)

/* Our transaction ids are a 2-byte sequence number followed by a keyed hash
   of the request's number and of the port and address it went to.  A reply
   is only accepted if it matches the latest request with that sequence
   number, and only once, so nobody can feed us replies to requests we
   never sent, or replay one.  The hash is not cryptographic, but the key
   is secret and never leaves the process. */
#define TID_SEQ_LEN 2
#define TID_MAC_LEN 4
#define TID_LEN (TID_SEQ_LEN + TID_MAC_LEN)
/* Requests that can await a reply at once: one per sequence number.  The
   sequence number of a reply indexes the pending bitmap as it comes off
   the wire, so this must cover every value it can take. */
#define TID_SLOTS (1 << (8 * TID_SEQ_LEN))
#if TID_SEQ_LEN != 2
#error make_tid() and tid_take() read and write a 2-byte sequence number
#endif

/* How many confirmed nodes we keep per family: the pool replies are drawn
   from.  Bigger lists let a well-resourced server hand out a more diverse
   set of nodes.  The address hash makes lookups O(1), so this costs memory
   but not per-packet CPU: nodes are stored in compact wire format, about
   36 bytes (IPv4) or 48 bytes (IPv6) per slot.  Must be a power of two. */
#define CONFIRMED_LIST_SIZE 65536

/* How many fresh nodes we queue per family, waiting to be contacted.  This
   is a work queue drained at CRAWL_PER_SEC, so it is kept to a few seconds'
   worth: a bigger one would only make us contact nodes long after we heard
   of them.  Must be a power of two. */
#define FRESH_LIST_SIZE 1024

/* Request rate limit: burst capacity and steady refill (tokens per second).
   Sized for a server that is meant to answer a high query rate. */
#define MAX_TOKEN_BUCKET_TOKENS 8000
#define TOKEN_BUCKET_REFILL_PER_SEC 2000
#define TOKEN_BUCKET_CAP ((int64_t)MAX_TOKEN_BUCKET_TOKENS * 1000)

/* Outbound crawl rate per address family while it has fresh nodes to
   contact.  On the live DHT that is nearly always, so this is the steady
   rate, and it sets how fast the confirmed lists turn over.  It is
   independent of the inbound load: a busy server must not turn every
   incoming query into an extra outgoing one. */
#define CRAWL_PER_SEC 100
#if CRAWL_PER_SEC < 1 || CRAWL_PER_SEC > 1000
#error CRAWL_PER_SEC must be between 1 and 1000
#endif

/* With no fresh nodes, crawl a random confirmed or bootstrap node at a
   random interval below this. */
#define IDLE_CRAWL_MS 30000

/* Bootstrap nodes remembered per family, from the command line. */
#define MAX_SEEDS 32

/* Datagrams read per socket for each select() wakeup. */
#define DRAIN_BATCH 64

/* Requested socket receive buffer, to absorb bursts.  The kernel caps it at
   net.core.rmem_max. */
#define RCVBUF_SIZE (4 * 1024 * 1024)

/* Number of nodes returned in a find_node/get_peers reply.  IPv4 stays at
   BEP 5's K: jech's dht.c up to 0.22, as bundled in Transmission 2.x,
   discards a "nodes" string of 256 bytes or more, i.e. more than 9 nodes.
   Its "nodes6" limit is 1024 bytes, so IPv6 replies can carry more. */
#define NODES4_PER_REPLY 8
#define NODES6_PER_REPLY 16

/* Number of nodes we take from one reply, per family.  Honest nodes send
   8, some 16.  A datagram has room for far more, and that many would let a
   single reply displace a good part of the fresh queue. */
#define NODES_TAKEN_PER_REPLY 16

static const unsigned char zeroes[ID_LEN] = {0};
static const unsigned char v4prefix[16] = {
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xFF, 0xFF, 0, 0, 0, 0
};

static unsigned char myid[ID_LEN];

static uint64_t rng_state;
static uint64_t hash_seed;
static uint64_t tid_key[2];
static uint64_t tid_count;              /* requests sent so far */
static unsigned char tid_pending[TID_SLOTS / 8];    /* one bit per slot */

/* Monotonic time in milliseconds, refreshed at each main-loop wakeup. */
static int64_t now_ms;

static int64_t token_bucket_time;
static int64_t token_bucket_credit;     /* in thousandths of a token */

static FILE *dht_debug = NULL;

#ifdef __GNUC__
    __attribute__ ((format (printf, 1, 2)))
#endif
static void
debugf(const char *format, ...)
{
    va_list args;
    va_start(args, format);
    if(dht_debug) {
        vfprintf(dht_debug, format, args);
        fflush(dht_debug);
    }
    va_end(args);
}

static int64_t
monotonic_ms(void)
{
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (int64_t)ts.tv_sec * 1000 + ts.tv_nsec / 1000000;
}

/* xorshift64*: fast, and good enough for picking nodes and timeouts. */
static inline uint64_t
rand64(void)
{
    uint64_t x = rng_state;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    rng_state = x;
    return x * 0x2545F4914F6CDD1DULL;
}

/* Uniform in [0, n), without a division. */
static inline uint32_t
rand_below(uint32_t n)
{
    return (uint32_t)(((rand64() >> 32) * n) >> 32);
}

static void
rand_id(unsigned char *id)
{
    uint64_t r[3] = { rand64(), rand64(), rand64() };
    memcpy(id, r, ID_LEN);
}

static inline uint64_t
mix64(uint64_t x)
{
    x ^= x >> 33;
    x *= 0xff51afd7ed558ccdULL;
    x ^= x >> 33;
    x *= 0xc4ceb9fe1a85ec53ULL;
    x ^= x >> 33;
    return x;
}

/* Seeded hash.  The seed is random per process, so remote peers cannot
   pick addresses that all land in one bucket. */
static uint64_t
hash_bytes(uint64_t seed, const unsigned char *p, int len)
{
    uint64_t h = seed ^ (uint64_t)len;
    while(len > 0) {
        uint64_t w = 0;
        int n = MIN(len, 8);
        memcpy(&w, p, n);
        h = mix64(h ^ w);
        p += n;
        len -= n;
    }
    return h;
}

/* The address and port of a compact node: where a request to it goes and
   where its reply must come from. */
static inline const unsigned char *
node_addr(const unsigned char *node)
{
    return node + ID_LEN;
}

static inline int
node_addr_len(int node_len)
{
    return node_len - ID_LEN;
}

/* What tells nodes apart in our lists: the IPv4 address or the IPv6 /64,
   i.e. the start of the address.  A host gets one slot however many ports
   it answers on, and so does an IPv6 subnet however many of its addresses
   do.  Whoever holds a shorter IPv6 prefix still gets a slot per /64.  The
   price is that a node which moves to another port, or to another address
   of its /64, is not learnt again until its old entry has left the list. */
static inline int
node_host_len(int node_len)
{
    return node_len == COMPACT4_LEN ? 4 : 8;
}

static int
is_martian(const unsigned char *node, int node_len)
{
    const unsigned char *a = node_addr(node);
    if(node_len == COMPACT4_LEN) {
        return (a[4] == 0 && a[5] == 0) ||
            a[0] == 0 || a[0] == 127 || (a[0] & 0xE0) == 0xE0;
    } else {
        return (a[16] == 0 && a[17] == 0) ||
            a[0] == 0xFF ||
            (a[0] == 0xFE && (a[1] & 0xC0) == 0x80) ||
            (memcmp(a, zeroes, 15) == 0 && (a[15] == 0 || a[15] == 1)) ||
            memcmp(a, v4prefix, 12) == 0;
    }
}

/* Fill the address part of a compact node from a socket address.  Returns
   the compact length, or 0 for an unsupported address. */
static int
sockaddr_to_compact(const struct sockaddr *sa, socklen_t salen,
                    unsigned char *node)
{
    if(sa->sa_family == AF_INET && salen >= sizeof(struct sockaddr_in)) {
        const struct sockaddr_in *sin = (const struct sockaddr_in*)sa;
        memcpy(node + ID_LEN, &sin->sin_addr, 4);
        memcpy(node + ID_LEN + 4, &sin->sin_port, 2);
        return COMPACT4_LEN;
    }
    if(sa->sa_family == AF_INET6 && salen >= sizeof(struct sockaddr_in6)) {
        const struct sockaddr_in6 *sin6 = (const struct sockaddr_in6*)sa;
        memcpy(node + ID_LEN, &sin6->sin6_addr, 16);
        memcpy(node + ID_LEN + 16, &sin6->sin6_port, 2);
        return COMPACT6_LEN;
    }
    return 0;
}

static socklen_t
compact_to_sockaddr(const unsigned char *node, int node_len,
                    struct sockaddr_storage *ss)
{
    memset(ss, 0, sizeof(*ss));
    if(node_len == COMPACT4_LEN) {
        struct sockaddr_in *sin = (struct sockaddr_in*)ss;
        sin->sin_family = AF_INET;
        memcpy(&sin->sin_addr, node + ID_LEN, 4);
        memcpy(&sin->sin_port, node + ID_LEN + 4, 2);
        return sizeof(*sin);
    } else {
        struct sockaddr_in6 *sin6 = (struct sockaddr_in6*)ss;
        sin6->sin6_family = AF_INET6;
        memcpy(&sin6->sin6_addr, node + ID_LEN, 16);
        memcpy(&sin6->sin6_port, node + ID_LEN + 16, 2);
        return sizeof(*sin6);
    }
}

/* The keyed hash in the tid of request number count, sent to node. */
static void
tid_mac(unsigned char *mac, uint64_t count,
        const unsigned char *node, int node_len)
{
    /* The count is mixed before it seeds the hash.  Xored in directly, it
       would cancel against the leading address bytes, and a tid would be
       valid for some other, computable address under a later count. */
    const uint64_t h = mix64(hash_bytes(mix64(tid_key[0] ^ count),
                                        node_addr(node),
                                        node_addr_len(node_len)) ^
                             tid_key[1]);
    memcpy(mac, &h, TID_MAC_LEN);
}

/* Make the tid of a new request to node, and start expecting its reply. */
static void
make_tid(unsigned char *tid, const unsigned char *node, int node_len)
{
    const uint64_t count = tid_count++;
    const unsigned seq = count % TID_SLOTS;

    tid[0] = seq >> 8;
    tid[1] = seq & 0xFF;
    tid_mac(tid + TID_SEQ_LEN, count, node, node_len);
    tid_pending[seq / 8] |= 1 << (seq % 8);
}

/* Whether tid belongs to a request to node that still awaits its reply.
   If it does, that reply has now arrived: the tid won't be taken again. */
static int
tid_take(const unsigned char *tid, int tid_len,
         const unsigned char *node, int node_len)
{
    unsigned char expected[TID_MAC_LEN];
    unsigned seq;
    uint64_t count;

    if(tid_len != TID_LEN)
        return 0;
    seq = tid[0] << 8 | tid[1];
    if(!(tid_pending[seq / 8] & 1 << (seq % 8)))
        return 0;
    /* The latest request with this sequence number: an older one has had
       its slot reused, and its reply is no longer accepted. */
    count = tid_count - 1 - (tid_count - 1 - seq) % TID_SLOTS;
    tid_mac(expected, count, node, node_len);
    if(memcmp(expected, tid + TID_SEQ_LEN, TID_MAC_LEN) != 0)
        return 0;
    tid_pending[seq / 8] &= ~(1 << (seq % 8));
    return 1;
}

/* A ring of compact nodes, oldest at head.  Each slot is an int (the next
   slot in the same hash bucket, or -1) followed by the compact node, padded
   to keep the int aligned.  The hash index lets new_node() reject a host
   it already has in O(1). */

struct circular_list {
    int head;
    int tail;
    int mask;                   /* size - 1 */
    int node_len;
    int stride;
    int *hash;
    unsigned char *slots;
};

static inline int *
slot_next(const struct circular_list *list, int i)
{
    return (int*)(list->slots + (size_t)i * list->stride);
}

static inline unsigned char *
slot_node(const struct circular_list *list, int i)
{
    return list->slots + (size_t)i * list->stride + sizeof(int);
}

static inline int
list_elements(const struct circular_list *list)
{
    return (list->tail - list->head) & list->mask;
}

static inline int
list_empty(const struct circular_list *list)
{
    return list->head == list->tail;
}

static inline int
list_free(const struct circular_list *list)
{
    return list->mask - list_elements(list);
}

/* The n-th oldest node. */
static inline unsigned char *
list_at(const struct circular_list *list, int n)
{
    return slot_node(list, (list->head + n) & list->mask);
}

static void
list_init(struct circular_list *list, int size, int node_len)
{
    int i;
    list->head = list->tail = 0;
    list->mask = size - 1;
    list->node_len = node_len;
    list->stride = (sizeof(int) + node_len + sizeof(int) - 1) &
        ~(sizeof(int) - 1);
    list->hash = malloc(size * sizeof(int));
    list->slots = malloc((size_t)size * list->stride);
    if(list->hash == NULL || list->slots == NULL) {
        perror("malloc");
        exit(1);
    }
    for(i = 0; i < size; i++)
        list->hash[i] = -1;
}

static inline uint64_t
node_hash(const unsigned char *node, int node_len)
{
    return hash_bytes(hash_seed, node_addr(node), node_host_len(node_len));
}

static int
list_contains(const struct circular_list *list, const unsigned char *node,
              uint64_t hash)
{
    int i;
    for(i = list->hash[hash & list->mask]; i != -1; i = *slot_next(list, i)) {
        if(memcmp(node_addr(slot_node(list, i)), node_addr(node),
                  node_host_len(list->node_len)) == 0)
            return 1;
    }
    return 0;
}

/* Drop the oldest node, unlinking it from its hash bucket. */
static void
list_drop_head(struct circular_list *list)
{
    int *link = &list->hash[node_hash(slot_node(list, list->head),
                                      list->node_len) & list->mask];
    while(*link != -1 && *link != list->head)
        link = slot_next(list, *link);
    if(*link != -1)
        *link = *slot_next(list, list->head);
    list->head = (list->head + 1) & list->mask;
}

static void
list_push(struct circular_list *list, const unsigned char *node,
          uint64_t hash)
{
    const unsigned bucket = hash & list->mask;
    memcpy(slot_node(list, list->tail), node, list->node_len);
    *slot_next(list, list->tail) = list->hash[bucket];
    list->hash[bucket] = list->tail;
    list->tail = (list->tail + 1) & list->mask;
    if(list->head == list->tail)
        list_drop_head(list);
}

/* Per address family state.  The fresh list holds nodes we have heard of
   but not heard from; the confirmed list holds nodes that answered us and
   is what we hand out. */

struct family {
    int sock;
    int node_len;
    int nodes_per_reply;
    struct circular_list fresh, confirmed;
    int64_t last_crawl;
    int64_t idle_ms;
    unsigned char seeds[MAX_SEEDS][COMPACT6_LEN];
    int nseeds;
};

static struct family families[2] = {   /* IPv4, IPv6 */
    { .node_len = COMPACT4_LEN, .nodes_per_reply = NODES4_PER_REPLY },
    { .node_len = COMPACT6_LEN, .nodes_per_reply = NODES6_PER_REPLY },
};

static inline struct family *
family_of(int node_len)
{
    return &families[node_len == COMPACT6_LEN];
}

static inline struct family *
other_family(const struct family *f)
{
    return &families[f == &families[0]];
}

/* We just learnt about a node, not necessarily a new one.  Confirm is 0 if
   another node told us about it, 1 if it sent us a message, 2 if it sent us
   a reply. */

static void
new_node(const unsigned char *node, int node_len, int confirm)
{
    struct family *f = family_of(node_len);
    struct circular_list *list = confirm == 2 ? &f->confirmed : &f->fresh;
    uint64_t hash;

    if(f->sock < 0 ||
       memcmp(node, zeroes, ID_LEN) == 0 || memcmp(node, myid, ID_LEN) == 0 ||
       is_martian(node, node_len))
        return;

    /* A node that sends us a request is most probably bootstrapping.
       We want to avoid getting our tables full of very young nodes -- only
       include such a node if we have plenty of space. */

    if(confirm == 1 && list_free(list) < 32)
        return;

    /* Don't spend crawl effort re-contacting a node we have already
       confirmed. */
    hash = node_hash(node, node_len);
    if(list_contains(list, node, hash) ||
       (list == &f->fresh && list_contains(&f->confirmed, node, hash)))
        return;

    list_push(list, node, hash);
}

static void
token_bucket_refill(void)
{
    int64_t elapsed = now_ms - token_bucket_time;
    token_bucket_time = now_ms;
    token_bucket_credit =
        MIN(token_bucket_credit + elapsed * TOKEN_BUCKET_REFILL_PER_SEC,
            TOKEN_BUCKET_CAP);
}

static inline int
token_bucket_empty(void)
{
    return token_bucket_credit < 1000;
}

static int
token_bucket(void)
{
    if(token_bucket_empty())
        return 0;
    token_bucket_credit -= 1000;
    return 1;
}

/* Message building.  We could use a proper bencoding printer, but the
   format of DHT messages is fairly stylised, so this seemed simpler.  Any
   overflow sets err and turns the rest into no-ops. */

struct wbuf {
    unsigned char *buf;
    int len;
    int cap;
    int err;
};

static unsigned char *
wb_reserve(struct wbuf *w, int n)
{
    unsigned char *p;
    if(w->err || n > w->cap - w->len) {
        w->err = 1;
        return NULL;
    }
    p = w->buf + w->len;
    w->len += n;
    return p;
}

static void
wb_put(struct wbuf *w, const void *src, int n)
{
    unsigned char *p = wb_reserve(w, n);
    if(p && n > 0)
        memcpy(p, src, n);
}

#define WB_LIT(w, s) wb_put((w), (s), (int)sizeof(s) - 1)

static void
wb_uint(struct wbuf *w, unsigned v)
{
    char tmp[10];
    int n = sizeof(tmp);
    do {
        tmp[--n] = '0' + v % 10;
        v /= 10;
    } while(v);
    wb_put(w, tmp + n, sizeof(tmp) - n);
}

static void
wb_string(struct wbuf *w, const void *s, int len)
{
    wb_uint(w, len);
    WB_LIT(w, ":");
    wb_put(w, s, len);
}

/* "d1:<kind>d2:id20:<myid>": opens the message and its argument (kind 'a')
   or reply (kind 'r') dictionary. */
static void
wb_open(struct wbuf *w, char kind)
{
    WB_LIT(w, "d1:");
    wb_put(w, &kind, 1);
    WB_LIT(w, "d2:id20:");
    wb_put(w, myid, ID_LEN);
}

/* "1:t<tid>1:v<version>1:y1:<y>e": closes the message. */
static void
wb_close(struct wbuf *w, const unsigned char *tid, int tid_len, char y)
{
    WB_LIT(w, "1:t");
    wb_string(w, tid, tid_len);
    WB_LIT(w, "1:v4:JB\0\0");
    WB_LIT(w, "1:y1:");
    wb_put(w, &y, 1);
    WB_LIT(w, "e");
}

static void
wb_send(const struct wbuf *w, const unsigned char *node, int node_len)
{
    struct sockaddr_storage ss;
    socklen_t sslen;

    if(w->err)
        return;
    sslen = compact_to_sockaddr(node, node_len, &ss);
    sendto(family_of(node_len)->sock, w->buf, w->len, 0,
           (struct sockaddr*)&ss, sslen);
}

static void
send_ping(const unsigned char *node, int node_len)
{
    unsigned char buf[128], tid[TID_LEN];
    struct wbuf w = { buf, 0, sizeof(buf), 0 };
    debugf("Sending ping.\n");
    make_tid(tid, node, node_len);
    wb_open(&w, 'a');
    WB_LIT(&w, "e1:q4:ping");
    wb_close(&w, tid, TID_LEN, 'q');
    wb_send(&w, node, node_len);
}

static void
send_find_node(const unsigned char *node, int node_len, int want_both)
{
    unsigned char buf[192], tid[TID_LEN], target[ID_LEN];
    struct wbuf w = { buf, 0, sizeof(buf), 0 };
    debugf("Sending find_node.\n");
    make_tid(tid, node, node_len);
    rand_id(target);
    wb_open(&w, 'a');
    WB_LIT(&w, "6:target20:");
    wb_put(&w, target, ID_LEN);
    if(want_both)
        WB_LIT(&w, "4:wantl2:n42:n6e");
    WB_LIT(&w, "e1:q9:find_node");
    wb_close(&w, tid, TID_LEN, 'q');
    wb_send(&w, node, node_len);
}

/* Append "nodes" or "nodes6" with up to nodes_per_reply distinct nodes
   picked at random from the family's confirmed list. */
static void
wb_random_nodes(struct wbuf *w, const struct family *f)
{
    const struct circular_list *list = &f->confirmed;
    int n = list_elements(list), k = MIN(n, f->nodes_per_reply);
    int picked[MAX(NODES4_PER_REPLY, NODES6_PER_REPLY)];
    unsigned char *p;
    int i, j;

    if(k == 0)
        return;

    if(f->node_len == COMPACT4_LEN)
        WB_LIT(w, "5:nodes");
    else
        WB_LIT(w, "6:nodes6");
    wb_uint(w, k * f->node_len);
    WB_LIT(w, ":");
    p = wb_reserve(w, k * f->node_len);
    if(p == NULL)
        return;

    for(i = 0; i < k; i++) {
        int r;
        if(n == k) {
            r = i;
        } else {
        again:
            r = rand_below(n);
            for(j = 0; j < i; j++)
                if(picked[j] == r)
                    goto again;
        }
        picked[i] = r;
        memcpy(p + i * f->node_len, list_at(list, r), f->node_len);
    }
}

/* Reply to a ping (want == 0) or find_node/get_peers.  A negative want means
   the querier didn't say: give it nodes of its own family. */
static void
send_reply(const unsigned char *node, int node_len,
           const unsigned char *tid, int tid_len, int want)
{
    unsigned char buf[2048];
    struct wbuf w = { buf, 0, sizeof(buf), 0 };

    if(want < 0)
        want = node_len == COMPACT4_LEN ? WANT4 : WANT6;

    wb_open(&w, 'r');
    if(want & WANT4)
        wb_random_nodes(&w, &families[0]);
    if(want & WANT6)
        wb_random_nodes(&w, &families[1]);
    WB_LIT(&w, "e");
    wb_close(&w, tid, tid_len, 'r');
    wb_send(&w, node, node_len);
}

static void
send_error(const unsigned char *node, int node_len,
           const unsigned char *tid, int tid_len,
           unsigned code, const char *message)
{
    unsigned char buf[256];
    struct wbuf w = { buf, 0, sizeof(buf), 0 };
    WB_LIT(&w, "d1:eli");
    wb_uint(&w, code);
    WB_LIT(&w, "e");
    wb_string(&w, message, strlen(message));
    WB_LIT(&w, "e");
    wb_close(&w, tid, tid_len, 'e');
    wb_send(&w, node, node_len);
}

/* Message parsing: a bounds-checked walk over the bencoded dictionary.
   Every returned pointer points into the receive buffer. */

struct message {
    int type;
    const unsigned char *tid;
    int tid_len;
    const unsigned char *id;    /* ID_LEN bytes, or NULL */
    const unsigned char *nodes;
    int nodes_len;
    const unsigned char *nodes6;
    int nodes6_len;
    int want;                   /* WANT4 | WANT6, or -1 if absent */
};

#define KEY_IS(k, klen, lit) \
    ((klen) == (int)sizeof(lit) - 1 && memcmp((k), (lit), (klen)) == 0)

/* Parse "<len>:<bytes>" at p.  Returns the position after it, or NULL if it
   is malformed or runs past e. */
static const unsigned char *
bdecode_string(const unsigned char *p, const unsigned char *e,
               const unsigned char **s, int *len)
{
    int n = 0;
    if(p >= e || *p < '0' || *p > '9')
        return NULL;
    while(p < e && *p >= '0' && *p <= '9') {
        n = n * 10 + (*p - '0');
        if(n > e - p)
            return NULL;
        p++;
    }
    if(p >= e || *p != ':')
        return NULL;
    p++;
    if(n > e - p)
        return NULL;
    *s = p;
    *len = n;
    return p + n;
}

/* Skip one value of any type. */
static const unsigned char *
bdecode_skip(const unsigned char *p, const unsigned char *e, int depth)
{
    const unsigned char *s;
    int len;

    if(p >= e || depth > 32)
        return NULL;

    switch(*p) {
    case 'i':
        p = memchr(p, 'e', e - p);
        return p ? p + 1 : NULL;
    case 'l':
    case 'd':
        p++;
        while(p < e && *p != 'e') {
            p = bdecode_skip(p, e, depth + 1);
            if(p == NULL)
                return NULL;
        }
        return p < e ? p + 1 : NULL;
    default:
        return bdecode_string(p, e, &s, &len);
    }
}

/* Parse the list after "want" at p (which points at 'l'). */
static const unsigned char *
parse_want(const unsigned char *p, const unsigned char *e, int *want)
{
    *want = 0;
    p++;
    while(p < e && *p != 'e') {
        const unsigned char *v;
        int vlen;

        if(*p < '0' || *p > '9') {
            p = bdecode_skip(p, e, 1);
        } else {
            p = bdecode_string(p, e, &v, &vlen);
            if(p == NULL)
                return NULL;
            if(KEY_IS(v, vlen, "n4"))
                *want |= WANT4;
            else if(KEY_IS(v, vlen, "n6"))
                *want |= WANT6;
            else
                debugf("eek... unexpected want flag\n");
        }
        if(p == NULL)
            return NULL;
    }
    return p < e ? p + 1 : NULL;
}

/* Parse the "a" or "r" dictionary at p, for a message of type m->type. */
static int
parse_body(const unsigned char *p, const unsigned char *e, struct message *m)
{
    const int is_query = m->type == FIND_NODE || m->type == GET_PEERS;

    p++;                        /* 'd' */
    while(p < e && *p != 'e') {
        const unsigned char *k, *v;
        int klen, vlen;

        p = bdecode_string(p, e, &k, &klen);
        if(p == NULL)
            return -1;

        if(KEY_IS(k, klen, "id")) {
            p = bdecode_string(p, e, &v, &vlen);
            if(p && vlen == ID_LEN)
                m->id = v;
        } else if(m->type == REPLY && KEY_IS(k, klen, "nodes")) {
            p = bdecode_string(p, e, &m->nodes, &m->nodes_len);
        } else if(m->type == REPLY && KEY_IS(k, klen, "nodes6")) {
            p = bdecode_string(p, e, &m->nodes6, &m->nodes6_len);
        } else if(is_query && KEY_IS(k, klen, "want") &&
                  p < e && *p == 'l') {
            p = parse_want(p, e, &m->want);
        } else {
            p = bdecode_skip(p, e, 1);
        }
        if(p == NULL)
            return -1;
    }
    return p < e ? 0 : -1;
}

static int
parse_message(const unsigned char *buf, int buflen, struct message *m)
{
    const unsigned char *p = buf, *e = buf + buflen;
    const unsigned char *y = NULL, *q = NULL, *a = NULL, *r = NULL, *body;
    int ylen = 0, qlen = 0;

    memset(m, 0, sizeof(*m));
    m->want = -1;

    if(p >= e || *p != 'd')
        return -1;
    p++;
    while(p < e && *p != 'e') {
        const unsigned char *k;
        int klen;

        p = bdecode_string(p, e, &k, &klen);
        if(p == NULL)
            return -1;

        if(KEY_IS(k, klen, "t")) {
            p = bdecode_string(p, e, &m->tid, &m->tid_len);
        } else if(KEY_IS(k, klen, "y")) {
            p = bdecode_string(p, e, &y, &ylen);
        } else if(KEY_IS(k, klen, "q")) {
            p = bdecode_string(p, e, &q, &qlen);
        } else {
            if(p < e && *p == 'd') {
                if(KEY_IS(k, klen, "a"))
                    a = p;
                else if(KEY_IS(k, klen, "r"))
                    r = p;
            }
            p = bdecode_skip(p, e, 1);
        }
        if(p == NULL)
            return -1;
    }
    if(p >= e || y == NULL || ylen != 1)
        return -1;

    if(y[0] == 'r') {
        m->type = REPLY;
        body = r;
    } else if(y[0] == 'q' && q != NULL) {
        if(KEY_IS(q, qlen, "ping"))
            m->type = PING;
        else if(KEY_IS(q, qlen, "find_node"))
            m->type = FIND_NODE;
        else if(KEY_IS(q, qlen, "get_peers"))
            m->type = GET_PEERS;
        else if(KEY_IS(q, qlen, "announce_peer"))
            m->type = ANNOUNCE_PEER;
        else
            return -1;
        body = a;
    } else {
        return -1;              /* errors, and anything else */
    }

    if(body && parse_body(body, e, m) < 0)
        return -1;

    return 0;
}

/* Whether an address is worth contacting when another node tells us about
   it: global unicast only, so we don't spend the crawl on (or send probes
   to) private, carrier-grade NAT or link-local addresses. */
static int
is_global(const unsigned char *node, int node_len)
{
    const unsigned char *a = node_addr(node);
    if(node_len == COMPACT6_LEN)
        return (a[0] & 0xE0) == 0x20;           /* 2000::/3 */
    return !(a[0] == 10 ||
             (a[0] == 100 && (a[1] & 0xC0) == 64) ||
             (a[0] == 169 && a[1] == 254) ||
             (a[0] == 172 && (a[1] & 0xF0) == 16) ||
             (a[0] == 192 && a[1] == 168));
}

static void
add_nodes(const unsigned char *nodes, int len, int node_len)
{
    int i;
    len = MIN(len, NODES_TAKEN_PER_REPLY * node_len);
    for(i = 0; i + node_len <= len; i += node_len)
        if(is_global(nodes + i, node_len))
            new_node(nodes + i, node_len, 0);
}

static void
handle_reply(const struct message *m, const unsigned char *node, int node_len)
{
    /* new_node() won't list a sender without an id, so it would stay
       eligible for crawling, and get to tell us about more nodes on every
       pass of the fresh queue instead of once per stay in the confirmed
       list. */
    if(memcmp(node, zeroes, ID_LEN) == 0) {
        debugf("Reply without an id!\n");
        return;
    }
    if(!tid_take(m->tid, m->tid_len, node, node_len)) {
        debugf("Unexpected reply!\n");
        return;
    }
    if(m->nodes_len % COMPACT4_LEN != 0 ||
       m->nodes6_len % COMPACT6_LEN != 0) {
        debugf("Unexpected length for node info!\n");
        return;
    }
    debugf("Reply!\n");
    new_node(node, node_len, 2);
    add_nodes(m->nodes, m->nodes_len, COMPACT4_LEN);
    add_nodes(m->nodes6, m->nodes6_len, COMPACT6_LEN);
}

/* Read and handle one datagram from the given socket.  Returns 1 if a
   datagram was consumed, 0 if the socket was dry or on error. */

static int
process_incoming(int s)
{
    static const char query_end[] = "1:y1:qe";
    const int qlen = sizeof(query_end) - 1;
    unsigned char buf[1536];
    unsigned char node[COMPACT6_LEN];
    struct sockaddr_storage source;
    socklen_t sourcelen = sizeof(source);
    struct message m;
    int rc, node_len;

    rc = recvfrom(s, buf, sizeof(buf), 0, (struct sockaddr*)&source,
                  &sourcelen);
    if(rc < 0)
        return 0;

    if(rc >= (int)sizeof(buf)) {
        debugf("Overlong message.\n");
        return 1;
    }

    node_len = sockaddr_to_compact((struct sockaddr*)&source, sourcelen, node);
    if(node_len == 0 || is_martian(node, node_len))
        return 1;

    /* Under a flood most queries get dropped; don't parse those.  Keys are
       sorted, so a well-formed query ends like this.  Anything else is
       parsed and rate limited below as usual. */
    if(token_bucket_empty() && rc >= qlen &&
       memcmp(buf + rc - qlen, query_end, qlen) == 0) {
        debugf("Dropping request due to rate limiting.\n");
        return 1;
    }

    if(parse_message(buf, rc, &m) < 0)
        return 1;

    /* An id-less message is answered, but new_node() won't store it. */
    memcpy(node, m.id ? m.id : zeroes, ID_LEN);
    if(memcmp(node, myid, ID_LEN) == 0) {
        debugf("Received message from self.\n");
        return 1;
    }

    if(m.type != REPLY && !token_bucket()) {
        debugf("Dropping request due to rate limiting.\n");
        return 1;
    }

    switch(m.type) {
    case REPLY:
        handle_reply(&m, node, node_len);
        break;
    case PING:
        debugf("Ping (%d)!\n", m.tid_len);
        new_node(node, node_len, 1);
        debugf("Sending pong.\n");
        send_reply(node, node_len, m.tid, m.tid_len, 0);
        break;
    case FIND_NODE:
    case GET_PEERS:
        debugf("%s", m.type == FIND_NODE ? "Find node!\n" : "Get peers!\n");
        new_node(node, node_len, 1);
        debugf("Sending nodes (%d).\n", m.want);
        send_reply(node, node_len, m.tid, m.tid_len, m.want);
        break;
    case ANNOUNCE_PEER:
        debugf("Announce peer!\n");
        send_error(node, node_len, m.tid, m.tid_len,
                   203, "This node doesn't accept announces");
        break;
    }

    return 1;
}

/* Read up to DRAIN_BATCH datagrams from each ready socket, alternating so
   a busy socket can't starve the other. */
static void
drain(int ready4, int ready6)
{
    int i;
    token_bucket_refill();
    for(i = 0; i < DRAIN_BATCH && (ready4 || ready6); i++) {
        if(ready4)
            ready4 = process_incoming(families[0].sock);
        if(ready6)
            ready6 = process_incoming(families[1].sock);
    }
}

static int64_t
crawl_due(const struct family *f)
{
    return f->last_crawl +
        (list_empty(&f->fresh) ? f->idle_ms : 1000 / CRAWL_PER_SEC);
}

/* Send one request to keep the lists fed: to a fresh node if there is one,
   else to a random confirmed or bootstrap node.  Bootstrap nodes stay in
   that draw, so they matter while the confirmed list is small (or full of
   dead nodes) and fade out as it grows.  Their addresses were resolved
   once, at startup. */
static void
crawl(struct family *f)
{
    const struct family *o = other_family(f);
    const int want_both = o->sock >= 0 && list_free(&o->fresh) > 8;

    if(!list_empty(&f->fresh)) {
        /* Nearly full: confirm what we have rather than learn more. */
        const unsigned char *node = list_at(&f->fresh, 0);
        if(list_free(&f->fresh) < 8)
            send_ping(node, f->node_len);
        else
            send_find_node(node, f->node_len, want_both);
        list_drop_head(&f->fresh);
    } else if(f->nseeds + list_elements(&f->confirmed) > 0) {
        const int r = rand_below(f->nseeds + list_elements(&f->confirmed));
        send_find_node(r < f->nseeds ?
                       f->seeds[r] : list_at(&f->confirmed, r - f->nseeds),
                       f->node_len, want_both);
    }

    f->last_crawl = now_ms;
    f->idle_ms = rand_below(IDLE_CRAWL_MS);
}

static void
read_random(void *buf, size_t len)
{
    int fd = open("/dev/urandom", O_RDONLY);
    if(fd < 0 || read(fd, buf, len) != (ssize_t)len) {
        perror("/dev/urandom");
        exit(1);
    }
    close(fd);
}

static int
open_socket(int af, int port)
{
    const char *name = af == AF_INET ? "IPv4" : "IPv6";
    struct sockaddr_storage ss;
    socklen_t sslen;
    int s, rc, one = 1, rcvbuf = RCVBUF_SIZE;

    s = socket(af, SOCK_DGRAM, 0);
    if(s < 0) {
        fprintf(stderr, "socket(%s): %s\n", name, strerror(errno));
        return -1;
    }

    memset(&ss, 0, sizeof(ss));
    if(af == AF_INET) {
        struct sockaddr_in *sin = (struct sockaddr_in*)&ss;
        sin->sin_family = AF_INET;
        sin->sin_port = htons(port);
        sslen = sizeof(*sin);
    } else {
        struct sockaddr_in6 *sin6 = (struct sockaddr_in6*)&ss;
        rc = setsockopt(s, IPPROTO_IPV6, IPV6_V6ONLY, &one, sizeof(one));
        if(rc < 0) {
            perror("setsockopt(IPV6_V6ONLY)");
            exit(1);
        }
        /* BEP-32 mandates that we should bind this socket to one of our
           global IPv6 addresses.  This program binds the wildcard. */
        sin6->sin6_family = AF_INET6;
        sin6->sin6_port = htons(port);
        sslen = sizeof(*sin6);
    }

    if(bind(s, (struct sockaddr*)&ss, sslen) < 0) {
        fprintf(stderr, "bind(%s): %s\n", name, strerror(errno));
        exit(1);
    }

    rc = fcntl(s, F_GETFL, 0);
    if(rc < 0 || fcntl(s, F_SETFL, rc | O_NONBLOCK) < 0) {
        perror("fcntl");
        exit(1);
    }

    /* Best effort. */
    setsockopt(s, SOL_SOCKET, SO_RCVBUF, &rcvbuf, sizeof(rcvbuf));

    return s;
}

/* Remember the addresses of a bootstrap node given on the command line.
   One that doesn't resolve is skipped: the others may still do. */
static void
add_seed(const char *host, const char *service)
{
    struct addrinfo hints, *info, *infop;
    int rc;

    memset(&hints, 0, sizeof(hints));
    hints.ai_socktype = SOCK_DGRAM;
    if(families[0].sock < 0)
        hints.ai_family = AF_INET6;
    else if(families[1].sock < 0)
        hints.ai_family = AF_INET;
    rc = getaddrinfo(host, service, &hints, &info);
    if(rc != 0) {
        fprintf(stderr, "Ignoring bootstrap node %s: %s\n",
                host, gai_strerror(rc));
        return;
    }
    for(infop = info; infop; infop = infop->ai_next) {
        unsigned char node[COMPACT6_LEN];
        int node_len = sockaddr_to_compact(infop->ai_addr, infop->ai_addrlen,
                                           node);
        struct family *f;
        /* Replies from a martian address would be dropped anyway. */
        if(node_len == 0 || is_martian(node, node_len))
            continue;
        f = family_of(node_len);
        if(f->nseeds >= MAX_SEEDS) {
            fprintf(stderr, "Too many bootstrap nodes, ignoring %s.\n", host);
            continue;
        }
        /* A placeholder id; the node's reply carries the real one. */
        rand_id(node);
        memcpy(f->seeds[f->nseeds++], node, node_len);
    }
    freeaddrinfo(info);
}

int
main(int argc, char **argv)
{
    int port, quiet = 0, ipv4 = 1, ipv6 = 1;
    int opt, rc, i, fam;
    uint64_t seeds[4];

    while((opt = getopt(argc, argv, "q46")) >= 0) {
        switch(opt) {
        case 'q':
            quiet = 1;
            break;
        case '4':
            ipv6 = 0;
            break;
        case '6':
            ipv4 = 0;
            break;
        default:
            goto usage;
        }
    }

    i = optind;

    /* A port, then (node, port) pairs. */
    if(argc - i < 1 || (argc - i - 1) % 2 != 0)
        goto usage;

    port = atoi(argv[i++]);
    if(port <= 0 || port >= 0x10000)
        goto usage;

    families[0].sock = ipv4 ? open_socket(AF_INET, port) : -1;
    families[1].sock = ipv6 ? open_socket(AF_INET6, port) : -1;
    if(families[0].sock < 0 && families[1].sock < 0) {
        fprintf(stderr, "Eek!\n");
        exit(1);
    }

    read_random(myid, sizeof(myid));
    read_random(seeds, sizeof(seeds));
    rng_state = seeds[0] | 1;
    hash_seed = seeds[1];
    tid_key[0] = seeds[2];
    tid_key[1] = seeds[3];

    for(fam = 0; fam < 2; fam++) {
        /* A closed family's zeroed lists simply read as empty. */
        if(families[fam].sock < 0)
            continue;
        list_init(&families[fam].fresh, FRESH_LIST_SIZE,
                  families[fam].node_len);
        list_init(&families[fam].confirmed, CONFIRMED_LIST_SIZE,
                  families[fam].node_len);
    }

    if(!quiet)
        dht_debug = stdout;

    if(i < argc) {
        for(; i < argc; i += 2)
            add_seed(argv[i], argv[i + 1]);
        /* Bootstrap nodes are only resolved here.  If we were given some
           and can use none, exit, so that whoever started us tries again.
           Running on, we would only have the nodes that query us to crawl,
           and those are mostly young ones. */
        if(families[0].nseeds + families[1].nseeds == 0) {
            fprintf(stderr, "No usable bootstrap node.\n");
            exit(1);
        }
    }
    for(fam = 0; fam < 2; fam++) {
        for(i = 0; i < families[fam].nseeds; i++)
            new_node(families[fam].seeds[i], families[fam].node_len, 0);
    }

    now_ms = monotonic_ms();
    token_bucket_time = now_ms;
    token_bucket_credit = TOKEN_BUCKET_CAP;

    while(1) {
        struct timeval tv;
        fd_set readfds;
        int64_t wait = IDLE_CRAWL_MS;

        now_ms = monotonic_ms();

        /* Outbound requests are paced by time, not by how many packets
           arrive, so heavy inbound load can't drive a feedback loop. */
        FD_ZERO(&readfds);
        for(fam = 0; fam < 2; fam++) {
            if(families[fam].sock < 0)
                continue;
            if(now_ms >= crawl_due(&families[fam]))
                crawl(&families[fam]);
            wait = MIN(wait, crawl_due(&families[fam]) - now_ms);
            FD_SET(families[fam].sock, &readfds);
        }
        tv.tv_sec = wait / 1000;
        tv.tv_usec = (wait % 1000) * 1000;

        debugf("%d+%d %d+%d\n",
               list_elements(&families[0].confirmed),
               list_elements(&families[1].confirmed),
               list_elements(&families[0].fresh),
               list_elements(&families[1].fresh));

        rc = select(MAX(families[0].sock, families[1].sock) + 1,
                    &readfds, NULL, NULL, &tv);

        if(rc < 0) {
            if(errno != EINTR) {
                perror("select");
                sleep(1);
            }
            continue;
        }

        if(rc > 0) {
            now_ms = monotonic_ms();
            drain(families[0].sock >= 0 &&
                  FD_ISSET(families[0].sock, &readfds),
                  families[1].sock >= 0 &&
                  FD_ISSET(families[1].sock, &readfds));
        }
    }

 usage:
    fprintf(stderr, "dht-bootstrap [-q] [-4] [-6] port [node port...]\n");
    exit(1);
}
