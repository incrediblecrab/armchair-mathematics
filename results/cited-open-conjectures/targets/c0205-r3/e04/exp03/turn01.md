```python
from collections import Counter
from itertools import combinations
from random import Random
import numpy as np

def deletions(n, t):
    return [sum(1 << v for v in s)
            for j in range(t + 1) for s in combinations(range(n), j)]

def vertices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def reverse(g):
    r = [0] * len(g)
    for u, row in enumerate(g):
        for v in vertices(row):
            r[v] |= 1 << u
    return r

def reach(g, start, live):
    seen = todo = start
    while todo and seen != live:
        b = todo & -todo
        new = g[b.bit_length() - 1] & live & ~seen
        todo = (todo ^ b) | new
        seen |= new
    return seen

def failed_cut(g, r, deletions_to_test):
    full = (1 << len(g)) - 1
    for s in deletions_to_test:
        live = full ^ s
        start = live & -live
        f = reach(g, start, live)
        if f != live:
            return s, f
        b = reach(r, start, live)
        if b != live:
            return s, live ^ b
    return None

n = 16
F = (1 << n) - 1
B = [1 << v for v in range(n)]
S2, S3 = deletions(n, 2), deletions(n, 3)
S17 = deletions(17, 3)
assert (len(S2), len(S3), len(S17)) == (137, 697, 834)
host = [F ^ b for b in B]
for U, T in [(range(6), range(6, 9)), (range(4, 10), range(10, 13))]:
    allowed = sum(B[v] for v in (*U, *T))
    for u in U:
        host[u] &= allowed
assert all(host[u] & B[(u + j) % n] for u in range(n) for j in (1, 2, 3))
assert failed_cut(host, reverse(host), S2) is None

def core(seed):
    g = host.copy()
    r = reverse(g)
    order = [(u, v) for u, row in enumerate(g) for v in vertices(row)]
    Random(seed).shuffle(order)
    for u, v in order:
        g[u] ^= B[v]
        r[v] ^= B[u]
        out_u, in_v = g[u].bit_count(), r[v].bit_count()
        if (min(out_u, in_v) < 3
            or out_u == r[u].bit_count() == 3
            or in_v == g[v].bit_count() == 3
            or failed_cut(g, r, S2) is not None):
            g[u] |= B[v]
            r[v] |= B[u]
    assert r == reverse(g) and failed_cut(g, r, S2) is None
    assert all(max(x.bit_count(), y.bit_count()) > 3 for x, y in zip(g, r))
    return g, r

def scc_edges(g, r):
    # Store one deletion witness per distinct source/sink SCC mask.
    sources, sinks = {}, {}
    for s in S3:
        live = left = F ^ s
        while left:
            pivot = left & -left
            c = reach(g, pivot, left) & reach(r, pivot, left)
            outside = live ^ c
            if not outside:
                sources.setdefault(c, s)
                sinks.setdefault(c, s)
            else:
                vs = tuple(vertices(c))
                if not any(r[v] & outside for v in vs):
                    sources.setdefault(c, s)
                if not any(g[v] & outside for v in vs):
                    sinks.setdefault(c, s)
            left ^= c
    return sources, sinks

def reduce_edges(edges):
    result = []
    for c in sorted(edges, key=lambda x: (x.bit_count(), x)):
        if not any(c & a == a for a in result):
            result.append(c)
    return result

masks = np.arange(1 << n, dtype=np.int32)

def blockers(edges):
    reduced = reduce_edges(edges)
    hit = np.ones(1 << n, dtype=bool)
    for c in reduced:
        hit &= (masks & c) != 0
    minimal = hit.copy()
    for b in B:
        minimal &= ((masks & b) == 0) | ~hit[masks ^ b]
    result = np.flatnonzero(minimal).tolist()
    for m in result:
        assert m.bit_count() >= 4
        assert all(any(m & c == B[v] for c in reduced) for v in vertices(m))
    return result

def extend(g, o, i):
    return [row | (((i >> v) & 1) << n) for v, row in enumerate(g)] + [o]

def audit(g):
    r = reverse(g)
    assert failed_cut(g, r, S17) is None
    cert, deletable = {}, []
    for u, row in enumerate(g):
        for v in vertices(row):
            g[u] ^= 1 << v
            r[v] ^= 1 << u
            w = failed_cut(g, r, S17)
            if w is None:
                deletable.append((u, v))
            else:
                s, U = w
                W = ((1 << len(g)) - 1) ^ (s | U)
                assert U & (1 << u) and W & (1 << v)
                assert not any(g[x] & W for x in vertices(U))
                cert[u, v] = w
            g[u] |= 1 << v
            r[v] |= 1 << u
    return cert, deletable

total = Counter()
best = None
best_graph = None
cores_seen = set()
print("seed m non3critical outBlockers inBlockers pairs degreePass "
      "minDeletableAmongPass closest_(num44,deletable) min44AmongMinimal", flush=True)

for seed in range(16):
    g, r = core(seed)
    cores_seen.add(tuple(g))
    sources, sinks = scc_edges(g, r)
    outs, ins = blockers(sources), blockers(sinks)

    # An old arc can survive deletion only if H-e passes the z-deleted
    # tests AND the two contact masks hit all SCCs required by H-e.
    survival = []
    for u, row in enumerate(g):
        for v in vertices(row):
            g[u] ^= B[v]
            r[v] ^= B[u]
            if failed_cut(g, r, S2) is None:
                es, et = scc_edges(g, r)
                es, et = reduce_edges(es), reduce_edges(et)
                good_o = {o for o in outs if all(o & c for c in es)}
                good_i = {i for i in ins if all(i & c for c in et)}
                survival.append(((u, v), good_o, good_i))
            g[u] |= B[v]
            r[v] |= B[u]

    hist = Counter()
    for o in outs:
        for i in ins:
            D = extend(g, o, i)
            balanced = sum(x.bit_count() == y.bit_count() == 4
                           for x, y in zip(D, reverse(D)))
            deletable = tuple(e for e, os, Is in survival if o in os and i in Is)
            d = len(deletable)
            hist[balanced, d] += 1
            key = balanced, d, seed, o, i
            if best is None or key < best:
                best, best_graph, best_deletable = key, D, deletable
    total.update(hist)
    passed = {d: count for (b, d), count in hist.items() if b == 0}
    print(seed, sum(x.bit_count() for x in g), len(survival), len(outs), len(ins),
          hist.total(), sum(passed.values()), min(passed, default=None), min(hist),
          min((b for b, d in hist if d == 0), default=None), flush=True)

print("distinct labeled cores:", len(cores_seen))
print("total blocker pairs:", total.total())
print("degree-pass histogram {individually deletable old arcs: pairs}:",
      dict(sorted((d, count) for (b, d), count in total.items() if b == 0)))
print("degree-defect histogram {number of (4,4) vertices: pairs}:",
      {b: sum(c for (x, d), c in total.items() if x == b)
       for b in sorted({b for b, d in total})})

b, d, seed, o, i = best
cert, deletable = audit(best_graph)
assert tuple(deletable) == best_deletable
r = reverse(best_graph)
pairs = [(row.bit_count(), col.bit_count()) for row, col in zip(best_graph, r)]
assert pairs.count((4, 4)) == b
print("closest by (degree defects, deletable arcs): seed", seed,
      "N+(z)", list(vertices(o)), "N-(z)", list(vertices(i)))
print("17 outgoing masks in vertex order, hexadecimal, bit v denotes head v:",
      " ".join(f"{row:05x}" for row in best_graph))
print("(out,in) by vertex:", pairs)
print("direct audit: strong after all", len(S17), "deletions;",
      len(cert), "critical arcs; individually deletable:", deletable)
if b == d == 0:
    print("COUNTEREXAMPLE: (tail,head,S-mask,U-mask), sole crossing U -> V\\(U union S):")
    print([(u, v, s, U) for (u, v), (s, U) in sorted(cert.items())])
```
