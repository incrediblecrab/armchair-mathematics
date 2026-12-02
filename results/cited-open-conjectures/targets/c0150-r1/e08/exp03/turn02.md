```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
import networkx as nx

P = 998244353
roots = (0, 1, 3, 4)
fork = nx.Graph([(0, 1), (0, 2), (0, 3), (3, 4)])

def parents(G, r=0):
    order = [r]
    seen = {r}
    p = bytearray([0])
    for i, v in enumerate(order):
        for u in G[v]:
            if u not in seen:
                seen.add(u)
                order.append(u)
                p.append(i)
    return bytes(p)

def ising(p, x, y, mod=0):
    a, b = [1]*len(p), [x]*len(p)
    for i in range(len(p)-1, 0, -1):
        j = p[i]
        a[j] *= y*a[i] + b[i]
        b[j] *= a[i] + y*b[i]
        if mod:
            a[j] %= mod
            b[j] %= mod
    return (a[0]+b[0]) % mod if mod else a[0]+b[0]

def lift(p, g):
    a = bytearray(p)
    for i in range(len(p)):
        k = len(a)
        a.extend(i if j == 0 else k+j-1 for j in g[1:])
    return bytes(a)

def shape(p):
    kids = [[] for _ in p]
    for i in range(len(p)-1, 0, -1):
        kids[p[i]].append(tuple(sorted(kids[i])))
    return tuple(sorted(kids[0]))

def layer(p):
    n = len(p)
    inc = [[] for _ in p]
    sub = [1 << i for i in range(n)]
    odd = 0
    for i in range(1, n):
        j = p[i]
        inc[j].append(i)
        inc[i].append(i)
        if not (odd >> j) & 1:
            odd |= 1 << i
    for i in range(n-1, 0, -1):
        sub[p[i]] |= sub[i]
    h = [0]*(n+1)
    for e in inc:
        for i, j in combinations(e, 2):
            k = (odd ^ sub[i] ^ sub[j]).bit_count()
            h[k] += 1
            h[n-k] += 1
    return tuple(h)

gadgets = {r: parents(fork, r) for r in roots}
jobs = []
for n in range(11, 19):
    seen, groups = {}, {}
    for G in nx.nonisomorphic_trees(n):
        p = parents(G)
        key = ising(p, 37, 101, P), ising(p, 401, 769, P)
        if key in seen:
            groups.setdefault(key, [seen[key]]).append(p)
        else:
            seen[key] = p
    base = 1 << (n+1)
    for group in groups.values():
        exact = defaultdict(list)
        for p in group:
            exact[ising(p, base**n, base)].append(p)
        for g in exact.values():
            for a, b in combinations(g, 2):
                for r in roots:
                    x, y = lift(a, gadgets[r]), lift(b, gadgets[r])
                    jobs.append((a, b, r, shape(x), shape(y), layer(x) == layer(y)))
assert len(jobs) == 420 and sum(t[-1] for t in jobs) == 146

def maxdeg(p):
    d = [0]*len(p)
    for i in range(1, len(p)):
        d[i] += 1
        d[p[i]] += 1
    return max(d)

D = max(max(maxdeg(a), maxdeg(b)) + fork.degree[r] for a, b, r, *_ in jobs)
N = max(5*len(a) for a, *_ in jobs)

def make_counter(extra):
    # Any coloring within extra of the global minimum uses colors <= D+extra:
    # a higher-colored vertex can be recolored with a free color in 0,...,D.
    colors = range(D+extra+1)
    bits = N * len(colors).bit_length() + 1
    digit = (1 << bits)-1
    mask = (1 << (bits*(extra+1)))-1

    @lru_cache(maxsize=4096)
    def msg(t):
        # Entries for each forbidden parent color, then one unrestricted entry.
        # (minimum weight, packed counts from that minimum through minimum+extra)
        kids = [msg(u) for u in t]
        m, b = list(colors), [1]*len(colors)
        for kid in kids:
            for c in colors:
                v, w = kid[c]
                m[c] += v
                b[c] = (b[c]*w) & mask
        low = min(m)
        parts = [((w << (bits*(v-low))) & mask) if v <= low+extra else 0
                 for v, w in zip(m, b)]
        total = sum(parts) & mask
        ans = [(low, (total-w) & mask) for w in parts]
        if m.count(low) == 1:
            i = m.index(low)
            second = min(v for j, v in enumerate(m) if j != i)
            rest = sum(w << (bits*(v-second))
                       for j, (v, w) in enumerate(zip(m, b))
                       if j != i and v <= second+extra)
            ans[i] = second, rest & mask
        return (*ans, (low, total))

    def first(x, y):
        u, h = msg(x)[-1]
        v, k = msg(y)[-1]
        lo = min(u, v)
        if u != v:
            return lo, lo, h & digit if u == lo else 0, k & digit if v == lo else 0
        z = h ^ k
        if not z:
            return None
        offset = ((z & -z).bit_length()-1)//bits
        return lo, lo+offset, (h >> (bits*offset)) & digit, (k >> (bits*offset)) & digit
    return first, msg.cache_clear

pending = list(range(len(jobs)))
results = {}
for extra in (3, 7, 15, 31, 63):
    first, clear = make_counter(extra)
    later = []
    for i in pending:
        _, _, _, x, y, _ = jobs[i]
        result = first(x, y)
        if result is None:
            later.append(i)
        else:
            results[i] = result
    clear()
    pending = later
    print("extra", extra, "unresolved", len(pending), flush=True)
    if not pending:
        break

hist = defaultdict(Counter)
for i, (lo, w, ca, cb) in results.items():
    hist[jobs[i][-1]][w-lo] += 1
print("first separating weight minus first occupied weight, by two-edge-layer equality:",
      {k: sorted(v.items()) for k, v in hist.items()})
for r in roots:
    ids = [i for i in results if jobs[i][2] == r]
    print("root", r, "first separating weight range",
          min(results[i][1] for i in ids), max(results[i][1] for i in ids))
for tied in (False, True):
    i = max((i for i in results if jobs[i][-1] == tied),
            key=lambda i: (results[i][1]-results[i][0], -len(jobs[i][0]), -i))
    a, b, r, *_ = jobs[i]
    print("longest agreement, two-edge-layer equal:", tied,
          "seed parents", tuple(a), tuple(b), "fork root", r,
          "(first occupied weight, first difference weight, counts A/B)", results[i])
```
