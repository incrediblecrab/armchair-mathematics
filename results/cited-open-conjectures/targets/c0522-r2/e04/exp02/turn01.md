```python
from itertools import product, permutations, combinations
from collections import Counter, defaultdict
from fractions import Fraction
import numpy as np

# Centers 0,10. In each half the three consecutive triples after the center
# are the triangles. Allocate missing pairs in row-major matrix order.
def graph(m, cc):
    g = np.zeros((20, 20), dtype=bool)
    def edge(u, v, present=True):
        g[u, v] = g[v, u] = present
    g[:10, 10:] = g[10:, :10] = True
    edge(0, 10, bool(cc))
    for c in (0, 10):
        for v in range(c + 1, c + 10):
            edge(c, v)
        for i in range(3):
            for u, v in combinations(range(c + 1 + 3*i, c + 4 + 3*i), 2):
                edge(u, v)
    left = [1, 4, 7]
    right = [11, 14, 17]
    for i, j in product(range(3), repeat=2):
        for _ in range(m[i][j]):
            edge(left[i], right[j], False)
            left[i] += 1
            right[j] += 1
    for i in range(3):
        for u in range(left[i], 4 + 3*i):
            edge(u, 10, False)
        for v in range(right[i], 14 + 3*i):
            edge(0, v, False)
    return g

# P[S] counts perfect matchings by choosing the partner of max(S).
# Each strided addition handles all masks with that partner present.
# Even on 20 vertices the complete-graph bound 19!! fits in uint32.
def counts(g):
    p = np.zeros(1 << 20, dtype=np.uint32)
    p[0] = 1
    for v in range(1, 20):
        n = 1 << v
        for u in range(v):
            if g[u, v]:
                src = p[:n].reshape(-1, 2, 1 << u)
                dst = p[n:2*n].reshape(-1, 2, 1 << u)
                dst[:, 1, :] += src[:, 0, :]
    return p

rows = [r for r in product(range(4), repeat=3) if sum(r) <= 3]
perms = list(permutations(range(3)))
seen, reps = set(), []
labeled = 0
for m in product(rows, repeat=3):
    if any(sum(col) > 3 for col in zip(*m)):
        continue
    labeled += 1
    if m in seen:
        continue
    orbit = {
        tuple(tuple(a[i][j] for j in c) for i in r)
        for a in (m, tuple(zip(*m))) for r in perms for c in perms
    }
    assert not (orbit & seen)
    seen.update(orbit)
    reps.append((m, len(orbit)))
assert len(seen) == labeled
print("feasible labeled matrices, matrix orbits:", labeled, len(reps), flush=True)

full = (1 << 20) - 1
ten = np.fromiter((s for s in range(full + 1) if s.bit_count() == 10),
                  dtype=np.int32, count=184756)
assert np.array_equal(ten[::-1], full ^ ten)
pairs = list(combinations(range(20), 2))
tests = {}
for u, v in pairs:
    em = (1 << u) | (1 << v)
    ix = np.flatnonzero((ten & em) == em).astype(np.int32)
    tests[u, v] = ix, ten[ix] ^ em

def kind(u, v):
    if (u < 10) == (v < 10):
        return "internal"
    return ("TT", "CT", "CC")[int(u == 0) + int(v == 10)]

byparam = defaultdict(Counter)
bad_hist, ext_bad_hist, cross_hist, internal_hist = Counter(), Counter(), Counter(), Counter()
samples = {}
best = None
best_key = None
reject_example = None
for m, orbit_size in reps:
    t = sum(map(sum, m))
    for cc in (0, 1):
        if 9 + t + cc < 12:
            continue
        a = byparam[t, cc]
        a["reps"] += 1
        a["labeled"] += orbit_size
        g = graph(m, cc)
        deg = g.sum(axis=1)
        assert deg.min() == 12 and deg[0] == deg[10] == 9 + t + cc
        p = counts(g)
        q = p[ten]
        ok = q > 0
        assert p[1023] == p[full ^ 1023] == 0
        assert p[full] > 0
        bad = int(np.count_nonzero(~ok))
        mismatch = int(np.count_nonzero(ok != ok[::-1]) // 2)
        bad_hist[bad, mismatch] += 1
        if mismatch:
            if reject_example is None:
                i = int(np.flatnonzero(~ok & ok[::-1])[0])
                reject_example = (m, cc, int(ten[i]), 0, int(q[::-1][i]))
            continue
        a["extendable"] += 1
        ext_bad_hist[bad] += 1
        # Both halves are matchable on eligible sets. The sentinel cannot
        # equal the count for an eight-set (at most 105).
        score = np.where(ok, q, np.uint32(1000))
        forced = Counter()
        witnesses = {}
        removable_cross = []
        cross_total = 0
        for u, v in pairs:
            if not g[u, v]:
                continue
            typ = kind(u, v)
            cross_total += int(typ != "internal")
            ix, smaller = tests[u, v]
            hit = score[ix] == p[smaller]
            if hit.any():
                j = int(np.argmax(hit))
                s = int(ten[ix[j]])
                cert = (s, int(p[s]), int(p[smaller[j]]), int(p[full ^ s]))
                witnesses[u, v] = cert
                forced[typ] += 1
                samples.setdefault(typ, (m, cc, (u, v), cert))
            elif typ != "internal":
                removable_cross.append((u, v))
        nc = forced["TT"] + forced["CT"] + forced["CC"]
        assert cross_total == 81 + t + cc == nc + len(removable_cross)
        cross_hist[forced["TT"], forced["CT"], forced["CC"]] += 1
        internal_hist[forced["internal"]] += 1
        a["min_forced_cross"] = min(a.get("min_forced_cross", nc), nc)
        a["max_forced_cross"] = max(a["max_forced_cross"], nc)
        if len(witnesses) == int(g.sum()) // 2:
            a["minimal"] += 1
            print("COUNTEREXAMPLE matrix, cc, degrees, witnesses:", m, cc,
                  deg.tolist(), witnesses, flush=True)
        key = (Fraction(nc, cross_total), len(witnesses))
        if best_key is None or key > best_key:
            best_key = key
            best = (m, cc, bad, dict(forced), cross_total,
                    removable_cross[0] if removable_cross else None)

print("t cc reps labeled extendable min/max_indispensable_cross minimal")
for (t, cc), a in sorted(byparam.items()):
    print(t, cc, a["reps"], a["labeled"], a["extendable"],
          (a.get("min_forced_cross"), a.get("max_forced_cross")), a["minimal"])
print("histogram (unmatchable ten-sets, unordered mismatching pairs):", sorted(bad_hist.items()))
print("extendable: unmatchable ten-sets histogram:", sorted(ext_bad_hist.items()))
print("extendable: indispensable (triangle-triangle, center-triangle, center-center):",
      sorted(cross_hist.items()))
print("extendable: indispensable internal edges:", sorted(internal_hist.items()))
print("sample forced edges (matrix, cc, edge, (S_mask, P(S), P(S-endpoints), P(complement))):", samples)
print("sample rejection (matrix, cc, S_mask, P(S), P(complement)):", reject_example)
print("highest fraction of indispensable cross edges (matrix, cc, bad, forced, cross_total, removable):", best)
if best is not None and best[-1] is not None:
    m, cc, _, _, _, (u, v) = best
    g = graph(m, cc)
    g[u, v] = g[v, u] = False
    p = counts(g)
    q = p[ten]
    zeros = ten[q == 0]
    print("direct recount after sample deletion: unmatchable masks", zeros[:20].tolist(),
          "total", len(zeros), "mismatching pairs",
          int(np.count_nonzero((q == 0) != (q[::-1] == 0))) // 2,
          "minimum positive ten-set count", int(q[q > 0].min()),
          "whole-graph perfect matchings", int(p[full]))
```
