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
#include <sys/time.h>
#include <arpa/inet.h>
#include <sys/types.h>
#include <sys/socket.h>
#include <netinet/in.h>
#include <sys/types.h>
#include <sys/socket.h>
#include <netdb.h>

/* We set sin_family to 0 to mark unused slots. */
#if AF_INET == 0 || AF_INET6 == 0
#error You lose
#endif

#if defined(__STDC_VERSION__) && __STDC_VERSION__ >= 199901L
/* nothing */
#elif defined(__GNUC__)
#define inline __inline
#if  (__GNUC__ >= 3)
#define restrict __restrict
#else
#define restrict /**/
#endif
#else
#define inline /**/
#define restrict /**/
#endif

#define MAX(x, y) ((x) >= (y) ? (x) : (y))
#define MIN(x, y) ((x) <= (y) ? (x) : (y))

static void send_ping(const struct sockaddr *sa, socklen_t salen,
                      const unsigned char *tid, int tid_len);
static void send_find_node(const struct sockaddr *sa, socklen_t salen,
                           const unsigned char *tid, int tid_len,
                           const unsigned char *target, int want);
static void send_reply(const struct sockaddr *sa, socklen_t salen,
                       const unsigned char *tid, int tid_len, int want);
static void send_error(const struct sockaddr *sa, socklen_t salen,
                       const unsigned char *tid, int tid_len,
                       unsigned code, const char *message);

enum { REPLY, PING, FIND_NODE, GET_PEERS, ANNOUNCE_PEER };

#define WANT4 1
#define WANT6 2

#define ID_LEN 20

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

static int parse_message(const unsigned char *buf, int buflen,
                         struct message *m);

static const unsigned char zeroes[20] = {0};
static const unsigned char v4prefix[16] = {
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xFF, 0xFF, 0, 0, 0, 0
};

static unsigned char myid[20];

static int dht_socket = -1;
static int dht_socket6 = -1;

struct node {
    unsigned char id[20];
    struct sockaddr_storage ss;
    socklen_t sslen;
    int hnext;                  /* next node in the same hash bucket, or -1 */
};

/* How many nodes we track per (family, confirmed) list.  Bigger lists let a
   well-resourced server hold and hand out a more diverse set of nodes.  With
   the O(1) address hash this costs memory but not per-packet CPU: each list is
   CIRCULAR_LIST_SIZE * (sizeof(struct node) + sizeof(int)) bytes, and there are
   four of them (~43 MB total at 65536).  Must be a power of two: the address
   hash masks with CIRCULAR_LIST_SIZE - 1. */
#define CIRCULAR_LIST_SIZE 65536

struct circular_list {
    int head;
    int tail;
    /* Hash index over the addresses currently in the list, so new_node()
       can reject duplicates in O(1) instead of scanning the whole ring.
       Each bucket holds the index of a node, chained through node.hnext;
       -1 marks an empty bucket or chain end. */
    int hash[CIRCULAR_LIST_SIZE];
    struct node nodes[CIRCULAR_LIST_SIZE];
};

struct circular_list v4_new, v6_new, v4_confirmed, v6_confirmed;

/* Request rate limit: burst capacity and steady refill (tokens per second).
   Sized for a server that is meant to answer a high query rate. */
#define MAX_TOKEN_BUCKET_TOKENS 8000
#define TOKEN_BUCKET_REFILL_PER_SEC 2000

#define TOKEN_BUCKET_CAP ((int64_t)MAX_TOKEN_BUCKET_TOKENS * 1000)

/* Number of nodes returned in a find_node/get_peers reply, per family. */
#define NODES_PER_REPLY 16

/* Outbound crawl rate while there are fresh nodes to contact.  This is
   independent of the inbound load: a busy server must not turn every
   incoming query into an extra outgoing one. */
#define CRAWL_PER_SEC 200
#if CRAWL_PER_SEC < 1 || CRAWL_PER_SEC > 1000
#error CRAWL_PER_SEC must be between 1 and 1000
#endif

/* Datagrams read per socket for each select() wakeup. */
#define DRAIN_BATCH 64

/* Requested socket receive buffer, to absorb bursts.  The kernel caps it at
   net.core.rmem_max. */
#define RCVBUF_SIZE (4 * 1024 * 1024)

/* Monotonic time in milliseconds, refreshed at each main-loop wakeup. */
static int64_t now_ms;

static int64_t token_bucket_time;
static int64_t token_bucket_credit;     /* in thousandths of a token */

FILE *dht_debug = NULL;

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

static int
is_martian(struct sockaddr *sa)
{
    switch(sa->sa_family) {
    case AF_INET: {
        struct sockaddr_in *sin = (struct sockaddr_in*)sa;
        const unsigned char *address = (const unsigned char*)&sin->sin_addr;
        return sin->sin_port == 0 ||
            (address[0] == 0) ||
            (address[0] == 127) ||
            ((address[0] & 0xE0) == 0xE0);
    }
    case AF_INET6: {
        struct sockaddr_in6 *sin6 = (struct sockaddr_in6*)sa;
        const unsigned char *address = (const unsigned char*)&sin6->sin6_addr;
        return sin6->sin6_port == 0 ||
            (address[0] == 0xFF) ||
            (address[0] == 0xFE && (address[1] & 0xC0) == 0x80) ||
            (memcmp(address, zeroes, 15) == 0 &&
             (address[15] == 0 || address[15] == 1)) ||
            (memcmp(address, v4prefix, 12) == 0);
    }

    default:
        return 0;
    }
}

/* Forget about the ``XOR-metric''.  An id is just a path from the
   root of the tree, so bits are numbered from the start. */

static inline int
id_cmp(const unsigned char *restrict id1, const unsigned char *restrict id2)
{
    /* Memcmp is guaranteed to perform an unsigned comparison. */
    return memcmp(id1, id2, 20);
}

/* Our transaction-ids are 4-bytes long, with the first two bytes identi-
   fying the kind of request, and the remaining two a sequence number in
   host order. */

static void
make_tid(unsigned char *tid_return, const char *prefix, unsigned short seqno)
{
    tid_return[0] = prefix[0] & 0xFF;
    tid_return[1] = prefix[1] & 0xFF;
    memcpy(tid_return + 2, &seqno, 2);
}

static int
tid_match(const unsigned char *tid, const char *prefix,
          unsigned short *seqno_return)
{
    if(tid[0] == (prefix[0] & 0xFF) && tid[1] == (prefix[1] & 0xFF)) {
        if(seqno_return)
            memcpy(seqno_return, tid + 2, 2);
        return 1;
    } else
        return 0;
}

static inline int
circular(int from, int to)
{
    int x = to - from;
    if(x < 0)
        return x + CIRCULAR_LIST_SIZE;
    return x;
}

static int
list_elements(struct circular_list *list)
{
    return circular(list->head, list->tail);
}

static int
list_empty(struct circular_list *list)
{
    return list_elements(list) == 0;
}

static int
list_free(struct circular_list *list)
{
    return circular(list->tail + 1, list->head);
}

/* The lists live in BSS, so their hash buckets start out zeroed; we must
   reset them to the -1 empty marker before use. */

static void
list_init(struct circular_list *list)
{
    int i;
    list->head = list->tail = 0;
    for(i = 0; i < CIRCULAR_LIST_SIZE; i++)
        list->hash[i] = -1;
}

static inline unsigned
hash_addr(const void *sa, socklen_t salen)
{
    const unsigned char *p = sa;
    unsigned h = 2166136261U;           /* FNV-1a */
    socklen_t k;
    for(k = 0; k < salen; k++) {
        h ^= p[k];
        h *= 16777619U;
    }
    return h & (CIRCULAR_LIST_SIZE - 1);
}

/* Link node `idx` (already populated) into its address bucket. */
static void
hash_insert(struct circular_list *list, int idx)
{
    unsigned b = hash_addr(&list->nodes[idx].ss, list->nodes[idx].sslen);
    list->nodes[idx].hnext = list->hash[b];
    list->hash[b] = idx;
}

/* Unlink node `idx` from its address bucket (called before it is evicted). */
static void
hash_remove(struct circular_list *list, int idx)
{
    unsigned b = hash_addr(&list->nodes[idx].ss, list->nodes[idx].sslen);
    int cur = list->hash[b];
    int prev = -1;
    while(cur != -1) {
        if(cur == idx) {
            if(prev == -1)
                list->hash[b] = list->nodes[cur].hnext;
            else
                list->nodes[prev].hnext = list->nodes[cur].hnext;
            return;
        }
        prev = cur;
        cur = list->nodes[cur].hnext;
    }
}

static int
list_contains(struct circular_list *list, struct sockaddr *sa, socklen_t salen)
{
    unsigned b = hash_addr(sa, salen);
    int cur = list->hash[b];
    while(cur != -1) {
        struct node *n = &list->nodes[cur];
        if(n->sslen == salen && memcmp(&n->ss, sa, salen) == 0)
            return 1;
        cur = n->hnext;
    }
    return 0;
}

static int
list_pop(struct circular_list *list,
         struct sockaddr_storage *ss, socklen_t *sslen)
{
    if(list->head == list->tail)
        return 0;

    memcpy(ss, &list->nodes[list->head].ss, list->nodes[list->head].sslen);
    *sslen = list->nodes[list->head].sslen;
    hash_remove(list, list->head);
    list->head = (list->head + 1) % CIRCULAR_LIST_SIZE;
    return 1;
}

static int
list_random(struct circular_list *list, unsigned char *id,
            struct sockaddr_storage *ss, socklen_t *sslen)
{
    int n;
    if(list->head == list->tail)
        return 0;

    n = random() % list_elements(list);
    n = (list->head + n) % CIRCULAR_LIST_SIZE;

    if(id)
        memcpy(id, &list->nodes[n].id, 20);
    memcpy(ss, &list->nodes[n].ss, list->nodes[n].sslen);
    *sslen = list->nodes[n].sslen;
    return 1;
}

/* We just learnt about a node, not necessarily a new one.  Confirm is 1 if
   the node sent a message, 2 if it sent us a reply. */

static int
new_node(const unsigned char *id, struct sockaddr *sa, socklen_t salen,
         int confirm)
{
    struct circular_list *list;

    if(sa->sa_family == AF_INET)
        list = confirm >= 2 ? &v4_confirmed : &v4_new;
    else if(sa->sa_family == AF_INET6)
        list = confirm >= 2 ? &v6_confirmed : &v6_new;
    else
        abort();

    /* A node that sends us a request is most probably bootstrapping.
       We want to avoid getting our tables full of very young nodes -- only
       include such a node if we have plenty of space. */

    if(confirm == 1 && list_free(list) < 32)
        return 0;

    if(list_contains(list, sa, salen))
        return 0;

    memcpy(&list->nodes[list->tail].id, id, 20);
    memcpy(&list->nodes[list->tail].ss, sa, salen);
    list->nodes[list->tail].sslen = salen;
    hash_insert(list, list->tail);
    list->tail = (list->tail + 1) % CIRCULAR_LIST_SIZE;
    if(list->head == list->tail) {
        hash_remove(list, list->head);
        list->head = (list->head + 1) % CIRCULAR_LIST_SIZE;
    }

    return 1;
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

static int
token_bucket(void)
{
    if(token_bucket_credit < 1000)
        return 0;
    token_bucket_credit -= 1000;
    return 1;
}

static int
send_request(struct circular_list *list, int dopop, int doping, int want)
{
    unsigned char ttid[4];
    struct sockaddr_storage ss;
    socklen_t sslen;
    int rc;

    if(list_empty(list))
        return 0;

    if(dopop) {
        rc = list_pop(list, &ss, &sslen);
        if(rc == 0)
            return 0;
    } else {
        rc = list_random(list, NULL, &ss, &sslen);
        if(rc == 0)
            return 0;
    }

    if(doping) {
        make_tid(ttid, "pn", 0);
        debugf("Sending ping.\n");
        send_ping((struct sockaddr*)&ss, sslen, ttid, 4);
        return 1;
    } else {
        unsigned char id[20];
        int i;
        for(i = 0; i < 20; i++)
            id[i] = random() & 0xFF;
        make_tid(ttid, "fn", 0);
        debugf("Sending find_node.\n");
        send_find_node((struct sockaddr*)&ss, sslen, ttid, 4, id, want);
        return 1;
    }
}

/* Read and handle one datagram from the given socket.  Returns 1 if a
   datagram was consumed, 0 if the socket was dry or on error. */

static int
process_incoming(int s)
{
    unsigned char buf[1536], id[ID_LEN];
    struct sockaddr_storage source_storage;
    struct sockaddr *source = (struct sockaddr*)&source_storage;
    socklen_t sourcelen = sizeof(source_storage);
    struct message m;
    int rc, i;

    rc = recvfrom(s, buf, sizeof(buf), 0, source, &sourcelen);
    if(rc < 0)
        return 0;

    if(sourcelen > sizeof(struct sockaddr_storage))
        return 1;

    if(is_martian(source))
        return 1;

    if(rc >= (int)sizeof(buf)) {
        debugf("Overlong message.\n");
        return 1;
    }

    if(parse_message(buf, rc, &m) < 0)
        return 1;

    /* A message without an id gets an all-zero one. */
    memcpy(id, m.id ? m.id : zeroes, ID_LEN);
    if(id_cmp(id, myid) == 0) {
        debugf("Received message from self.\n");
        return 1;
    }

    if(m.type != REPLY && !token_bucket()) {
        debugf("Dropping request due to rate limiting.\n");
        return 1;
    }

    switch(m.type) {
    case REPLY:
        if(m.tid_len != 4) {
            debugf("Broken node truncates transaction ids.\n");
            return 1;
        }
        if(tid_match(m.tid, "pn", NULL)) {
            debugf("Pong!\n");
            new_node(id, source, sourcelen, 2);
        } else if(tid_match(m.tid, "fn", NULL)) {
            debugf("Nodes found!\n");
            if(m.nodes_len % 26 != 0 || m.nodes6_len % 38 != 0) {
                debugf("Unexpected length for node info!\n");
            } else {
                new_node(id, source, sourcelen, 2);
                for(i = 0; i < m.nodes_len / 26; i++) {
                    const unsigned char *ni = m.nodes + i * 26;
                    struct sockaddr_in sin;
                    if(id_cmp(ni, myid) == 0)
                        continue;
                    memset(&sin, 0, sizeof(sin));
                    sin.sin_family = AF_INET;
                    memcpy(&sin.sin_addr, ni + 20, 4);
                    memcpy(&sin.sin_port, ni + 24, 2);
                    new_node(ni, (struct sockaddr*)&sin, sizeof(sin), 0);
                }
                for(i = 0; i < m.nodes6_len / 38; i++) {
                    const unsigned char *ni = m.nodes6 + i * 38;
                    struct sockaddr_in6 sin6;
                    if(id_cmp(ni, myid) == 0)
                        continue;
                    memset(&sin6, 0, sizeof(sin6));
                    sin6.sin6_family = AF_INET6;
                    memcpy(&sin6.sin6_addr, ni + 20, 16);
                    memcpy(&sin6.sin6_port, ni + 36, 2);
                    new_node(ni, (struct sockaddr*)&sin6, sizeof(sin6), 0);
                }
            }
        } else {
            debugf("Unexpected reply!\n");
        }
        break;
    case PING:
        debugf("Ping (%d)!\n", m.tid_len);
        new_node(id, source, sourcelen, 1);
        debugf("Sending pong.\n");
        send_reply(source, sourcelen, m.tid, m.tid_len, 0);
        break;
    case FIND_NODE:
    case GET_PEERS:
        debugf("%s", m.type == FIND_NODE ? "Find node!\n" : "Get peers!\n");
        new_node(id, source, sourcelen, 1);
        debugf("Sending nodes (%d).\n", m.want);
        send_reply(source, sourcelen, m.tid, m.tid_len, m.want);
        break;
    case ANNOUNCE_PEER:
        debugf("Announce peer!\n");
        send_error(source, sourcelen, m.tid, m.tid_len,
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
            ready4 = process_incoming(dht_socket);
        if(ready6)
            ready6 = process_incoming(dht_socket6);
    }
}

/* Send one request to keep the lists fed. */
static void
crawl(void)
{
    int send4, want;

    if(dht_socket6 < 0)
        send4 = 1;
    else if(dht_socket < 0)
        send4 = 0;
    else
        send4 = random() % 2;

    if(send4) {
        want = dht_socket6 >= 0 && list_free(&v6_new) > 8 ?
            (WANT4 | WANT6) : 0;
        if(!list_empty(&v4_new))
            send_request(&v4_new, 1, list_free(&v4_new) < 8, want);
        else if(!list_empty(&v4_confirmed))
            send_request(&v4_confirmed, 0, 0, want);
    } else {
        want = dht_socket >= 0 && list_free(&v4_new) > 8 ?
            (WANT4 | WANT6) : 0;
        if(!list_empty(&v6_new))
            send_request(&v6_new, 1, list_free(&v6_new) < 8, want);
        else if(!list_empty(&v6_confirmed))
            send_request(&v6_confirmed, 0, 0, want);
    }
}

/* Milliseconds between crawl() calls.  Draw is a per-crawl random value in
   [0, 1000), so the idle intervals stay random without being re-rolled
   every time the state is re-evaluated. */
static int64_t
crawl_interval_ms(int draw)
{
    if((dht_socket >= 0 && !list_empty(&v4_new)) ||
       (dht_socket6 >= 0 && !list_empty(&v6_new)))
        return 1000 / CRAWL_PER_SEC;
    if((dht_socket >= 0 && list_elements(&v4_confirmed) <= 16) ||
       (dht_socket6 >= 0 && list_elements(&v6_confirmed) <= 16))
        return draw;            /* bootstrapping: under a second */
    return draw * 30;           /* established: under 30 seconds */
}

int
main(int argc, char **argv)
{
    int port = 6881, quiet = 0, ipv4 = 1, ipv6 = 1;
    int opt, rc, i, draw, rcvbuf = RCVBUF_SIZE;
    int64_t last_crawl;
    unsigned char ttid[4];

    while(1) {
        opt = getopt(argc, argv, "q46");
        if(opt < 0)
            break;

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

    if(argc < i + 1)
        goto usage;

    port = atoi(argv[i++]);
    if(port <= 0 || port >= 0x10000)
        goto usage;

    if(ipv4) {
        dht_socket = socket(PF_INET, SOCK_DGRAM, 0);
        if(dht_socket < 0)
            perror("socket(IPv4)");
    }

    if(ipv6) {
        dht_socket6 = socket(PF_INET6, SOCK_DGRAM, 0);
        if(dht_socket6 < 0)
            perror("socket(IPv6)");
    }

    if(dht_socket < 0 && dht_socket6 < 0) {
        fprintf(stderr, "Eek!\n");
        exit(1);
    }

    if(dht_socket >= 0) {
        struct sockaddr_in sin;
        int rc;
        memset(&sin, 0, sizeof(sin));
        sin.sin_family = AF_INET;
        sin.sin_port = htons(port);
        rc = bind(dht_socket, (struct sockaddr*)&sin, sizeof(sin));
        if(rc < 0) {
            perror("bind(IPv4)");
            exit(1);
        }

        rc = fcntl(dht_socket, F_GETFL, 0);
        if(rc < 0) {
            perror("F_GETFL");
            exit(1);
        }
            
        rc = fcntl(dht_socket, F_SETFL, (rc | O_NONBLOCK));
        if(rc < 0) {
            perror("F_SETFL");
            exit(1);
        }

        /* Best effort. */
        setsockopt(dht_socket, SOL_SOCKET, SO_RCVBUF,
                   &rcvbuf, sizeof(rcvbuf));
    }

    if(dht_socket6 >= 0) {
        struct sockaddr_in6 sin6;
        int rc;
        int val = 1;

        rc = setsockopt(dht_socket6, IPPROTO_IPV6, IPV6_V6ONLY,
                        (char *)&val, sizeof(val));
        if(rc < 0) {
            perror("setsockopt(IPV6_V6ONLY)");
            exit(1);
        }

        /* BEP-32 mandates that we should bind this socket to one of our
           global IPv6 addresses.  In this program, this only happens if
           the user used the -b flag. */

        memset(&sin6, 0, sizeof(sin6));
        sin6.sin6_family = AF_INET6;
        sin6.sin6_port = htons(port);
        rc = bind(dht_socket6, (struct sockaddr*)&sin6, sizeof(sin6));
        if(rc < 0) {
            perror("bind(IPv6)");
            exit(1);
        }

        rc = fcntl(dht_socket6, F_GETFL, 0);
        if(rc < 0) {
            perror("F_GETFL");
            exit(1);
        }
            
        rc = fcntl(dht_socket6, F_SETFL, (rc | O_NONBLOCK));
        if(rc < 0) {
            perror("F_SETFL");
            exit(1);
        }

        /* Best effort. */
        setsockopt(dht_socket6, SOL_SOCKET, SO_RCVBUF,
                   &rcvbuf, sizeof(rcvbuf));
    }

    {
        int fd;
        unsigned int seed;

        fd = open("/dev/urandom", O_RDONLY);
        if(fd < 0) {
            perror("open(random)");
            exit(1);
        }

        rc = read(fd, myid, 20);
        if(rc < 20) {
            perror("open(random)");
            exit(1);
        }

        rc = read(fd, &seed, sizeof(seed));
        srandom(seed);

        close(fd);
    }

    if(!quiet)
        dht_debug = stdout;
    
    while(i < argc) {
        struct addrinfo hints, *info, *infop;
        memset(&hints, 0, sizeof(hints));
        hints.ai_socktype = SOCK_DGRAM;
        hints.ai_family = 0;
        if(dht_socket < 0)
            hints.ai_family = AF_INET6;
        else if(dht_socket6 < 0)
            hints.ai_family |= AF_INET;
        rc = getaddrinfo(argv[i], argv[i + 1], &hints, &info);
        if(rc != 0) {
            fprintf(stderr, "getaddrinfo: %s\n", gai_strerror(rc));
            exit(1);
        }

        i++;
        if(i >= argc)
            goto usage;

        infop = info;
        while(infop) {
            make_tid(ttid, "pn", 0);
            debugf("Sending ping.\n");
            send_ping(infop->ai_addr, infop->ai_addrlen, ttid, 4);
            infop = infop->ai_next;
        }
        freeaddrinfo(info);

        i++;
    }

    list_init(&v4_new);
    list_init(&v6_new);
    list_init(&v4_confirmed);
    list_init(&v6_confirmed);

    now_ms = monotonic_ms();
    token_bucket_time = now_ms;
    token_bucket_credit = TOKEN_BUCKET_CAP;
    last_crawl = now_ms;
    draw = random() % 1000;

    while(1) {
        struct timeval tv;
        fd_set readfds;
        int64_t interval, wait;

        now_ms = monotonic_ms();

        /* Outbound requests are paced by time, not by how many packets
           arrive, so heavy inbound load can't drive a feedback loop. */
        interval = crawl_interval_ms(draw);
        if(now_ms - last_crawl >= interval) {
            crawl();
            last_crawl = now_ms;
            draw = random() % 1000;
            interval = crawl_interval_ms(draw);
        }
        wait = MAX(last_crawl + interval - now_ms, 0);
        tv.tv_sec = wait / 1000;
        tv.tv_usec = (wait % 1000) * 1000;

        FD_ZERO(&readfds);
        if(dht_socket >= 0)
            FD_SET(dht_socket, &readfds);
        if(dht_socket6 >= 0)
            FD_SET(dht_socket6, &readfds);

        if(dht_debug)
            debugf("%d+%d %d+%d\n",
                   list_elements(&v4_confirmed), list_elements(&v6_confirmed),
                   list_elements(&v4_new), list_elements(&v6_new));

        rc = select(MAX(dht_socket, dht_socket6) + 1, &readfds, NULL, NULL,
                    &tv);

        if(rc < 0) {
            if(errno != EINTR) {
                perror("select");
                sleep(1);
            }
            continue;
        }

        if(rc > 0) {
            now_ms = monotonic_ms();
            drain(dht_socket >= 0 && FD_ISSET(dht_socket, &readfds),
                  dht_socket6 >= 0 && FD_ISSET(dht_socket6, &readfds));
        }
    }

 usage:
    fprintf(stderr, "dht-bootstrap [-q] [-4] [-6] port [node port...]\n");
    exit(1);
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
wb_send(const struct wbuf *w, const struct sockaddr *sa, socklen_t salen)
{
    int s;

    if(w->err)
        return;

    if(sa->sa_family == AF_INET)
        s = dht_socket;
    else if(sa->sa_family == AF_INET6)
        s = dht_socket6;
    else
        s = -1;

    if(s >= 0)
        sendto(s, w->buf, w->len, 0, sa, salen);
}

static void
send_ping(const struct sockaddr *sa, socklen_t salen,
          const unsigned char *tid, int tid_len)
{
    unsigned char buf[128];
    struct wbuf w = { buf, 0, sizeof(buf), 0 };
    wb_open(&w, 'a');
    WB_LIT(&w, "e1:q4:ping");
    wb_close(&w, tid, tid_len, 'q');
    wb_send(&w, sa, salen);
}

static void
send_find_node(const struct sockaddr *sa, socklen_t salen,
               const unsigned char *tid, int tid_len,
               const unsigned char *target, int want)
{
    unsigned char buf[192];
    struct wbuf w = { buf, 0, sizeof(buf), 0 };
    wb_open(&w, 'a');
    WB_LIT(&w, "6:target20:");
    wb_put(&w, target, ID_LEN);
    if(want > 0) {
        WB_LIT(&w, "4:wantl");
        if(want & WANT4)
            WB_LIT(&w, "2:n4");
        if(want & WANT6)
            WB_LIT(&w, "2:n6");
        WB_LIT(&w, "e");
    }
    WB_LIT(&w, "e1:q9:find_node");
    wb_close(&w, tid, tid_len, 'q');
    wb_send(&w, sa, salen);
}

static int
buffer_random_nodes(int af, unsigned char *nodes)
{
    struct circular_list *list;
    struct sockaddr_storage ss;
    socklen_t sslen;
    unsigned char id[20];
    int n;
    int rc;

    switch(af) {
    case AF_INET: list = &v4_confirmed; break;
    case AF_INET6: list = &v6_confirmed; break;
    default: abort();
    }

    n = 0;
    while(n < NODES_PER_REPLY) {
        rc = list_random(list, id, &ss, &sslen);
        if(rc < 1)
            break;
        switch(af) {
        case AF_INET: {
            struct sockaddr_in *sin = (struct sockaddr_in*)&ss;
            memcpy(nodes + n * 26, id, 20);
            memcpy(nodes + n * 26 + 20, &sin->sin_addr, 4);
            memcpy(nodes + n * 26 + 24, &sin->sin_port, 2);
            n++;
            break;
        }
        case AF_INET6: {
            struct sockaddr_in6 *sin6 = (struct sockaddr_in6*)&ss;
            memcpy(nodes + n * 38, id, 20);
            memcpy(nodes + n * 38 + 20, &sin6->sin6_addr, 16);
            memcpy(nodes + n * 38 + 36, &sin6->sin6_port, 2);
            n++;
            break;
        }
        default:
            abort();
        }
    }
    return n;
}

/* Reply to a ping (want == 0) or find_node/get_peers.  A negative want means
   the querier didn't say: give it nodes of its own family. */
static void
send_reply(const struct sockaddr *sa, socklen_t salen,
           const unsigned char *tid, int tid_len, int want)
{
    unsigned char buf[2048];
    unsigned char nodes[NODES_PER_REPLY * 26], nodes6[NODES_PER_REPLY * 38];
    struct wbuf w = { buf, 0, sizeof(buf), 0 };
    int n;

    if(want < 0)
        want = sa->sa_family == AF_INET ? WANT4 : WANT6;

    wb_open(&w, 'r');
    if(want & WANT4) {
        n = buffer_random_nodes(AF_INET, nodes);
        if(n > 0) {
            WB_LIT(&w, "5:nodes");
            wb_string(&w, nodes, n * 26);
        }
    }
    if(want & WANT6) {
        n = buffer_random_nodes(AF_INET6, nodes6);
        if(n > 0) {
            WB_LIT(&w, "6:nodes6");
            wb_string(&w, nodes6, n * 38);
        }
    }
    WB_LIT(&w, "e");
    wb_close(&w, tid, tid_len, 'r');
    wb_send(&w, sa, salen);
}

static void
send_error(const struct sockaddr *sa, socklen_t salen,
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
    wb_send(&w, sa, salen);
}

/* Message parsing: a bounds-checked walk over the bencoded dictionary.
   Every returned pointer points into the receive buffer. */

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
