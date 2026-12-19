```python
from itertools import combinations
from collections import Counter
import numpy as np

N = 20
INF = 19
FULL = (1 << N) - 1
V = range(19)

def edge(x, y):
    return (1 << x) | (1 << y)

def vertices(mask):
    return tuple(i for i in range(N) if mask & (1 << i))

F = {
    a: (edge(INF, a),) + tuple(edge((a+i) % 19, (a-i) % 19) for i in range(1, 10))
    for a in V
}
assert all(sum(f) == FULL for f in F.values())
assert len(set(e for f in F.values() for e in f)) == 190

# Take affine orbits of the seven omitted labels; retain their exact weights.
seen = set()
reps = []
for omitted in combinations(V, 7):
    mask = sum(1 << x for x in omitted)
    if mask in seen:
        continue
    orbit = {sum(1 << ((m*x+b) % 19) for x in omitted)
             for m in range(1, 19) for b in V}
    assert seen.isdisjoint(orbit)
    seen.update(orbit)
    reps.append((tuple(a for a in V if a not in omitted), len(orbit)))
assert len(seen) == 50388 and len(reps) == 154

pc = np.fromiter((s.bit_count() for s in range(FULL+1)), np.uint8, count=FULL+1)
levels = {k: np.flatnonzero(pc == k).astype(np.int32) for k in (2, 4, 6, 8, 10)}
ten = levels[10]
assert len(ten) == 184756 and np.array_equal(ten[::-1], FULL ^ ten)

# For each even size, precompute the terms of the least-vertex recurrence.
layers = []
for k, masks in levels.items():
    terms = {}
    for i in range(N-1):
        block = masks[(masks & ((2 << i)-1)) == (1 << i)]
        for j in range(i+1, N):
            dst = block[(block & (1 << j)) != 0]
            if dst.size:
                e = edge(i, j)
                terms[e] = (dst, dst ^ e)
    layers.append(terms)

factor_sets = {}
unrestricted = {}
for f in F.values():
    for e in f:
        factor_sets[e] = np.array(
            [e | a | b | c | d for a, b, c, d in combinations([q for q in f if q != e], 4)],
            dtype=np.int32)
        r = levels[8][(levels[8] & e) == 0]
        unrestricted[e] = (r | e, r)
        assert len(factor_sets[e]) == 126 and len(r) == 43758

# Counts never exceed 9!! = 945.
P = np.zeros(FULL+1, dtype=np.int16)
hist, weighted = Counter(), Counter()
status, status_weight = Counter(), Counter()
minimum_hist = Counter()
best_rank = (-1, -1)
best = extra_example = first_hit = first_bad = None
margin_floor = None

def certificate(e, s):
    s = int(s)
    return (vertices(e), vertices(s), (int(P[s]), int(P[s ^ e]), int(P[FULL ^ s])))

for idx, (labels, weight) in enumerate(reps, 1):
    edges = {e for a in labels for e in F[a]}
    assert len(edges) == 120
    P.fill(0)
    P[0] = 1
    for terms in layers:
        for e, (dst, src) in terms.items():
            if e in edges:
                P[dst] += P[src]

    counts = P[ten]
    zero = counts == 0
    ext = np.array_equal(zero, zero[::-1])
    universal = not zero.any()
    key = "all ten-sets matchable" if universal else (
        "extendable with unmatchable halves" if ext else "not extendable")
    status[key] += 1
    status_weight[key] += weight
    minimum_hist[int(counts.min())] += 1
    if not ext:
        if first_bad is None:
            s = int(ten[np.flatnonzero(zero & ~zero[::-1])[0]])
            first_bad = (labels, vertices(s), int(P[s]), int(P[FULL ^ s]))
        continue

    restricted, all_wit = {}, {}
    for e in sorted(edges):
        ts = factor_sets[e]
        w = np.flatnonzero(P[ts] == P[ts ^ e])
        if w.size:
            s = int(ts[w[0]])
            assert P[s] > 0 and P[FULL ^ s] > 0
            restricted[e] = all_wit[e] = s
            continue
        ts, rs = unrestricted[e]
        a, b = P[ts], P[rs]
        good = (a == b) & (b > 0)
        if not universal:
            good &= P[FULL ^ ts] > 0
        w = np.flatnonzero(good)
        if w.size:
            all_wit[e] = int(ts[w[0]])

    f, u = len(restricted), len(all_wit)
    hist[f, u] += 1
    weighted[f, u] += weight
    if u > f and extra_example is None:
        e = min(all_wit.keys() - restricted.keys())
        extra_example = (labels, certificate(e, all_wit[e]))
    removable = sorted(edges - all_wit.keys())
    removal = None
    if removable:
        e = removable[0]
        ts, rs = unrestricted[e]
        eligible = P[FULL ^ ts] > 0
        slack = P[ts[eligible]] - P[rs[eligible]]
        h = int(slack.argmin())
        d = int(slack[h])
        assert d > 0
        margin_floor = d if margin_floor is None else min(margin_floor, d)
        removal = (certificate(e, ts[eligible][h]), d)
    if (u, f) > best_rank:
        best_rank = (u, f)
        best = {"selected": labels, "orbit_size": weight, "factor": f, "unrestricted": u,
                "min_P10": int(counts.min()), "unmatchable_ten_sets": int(zero.sum()),
                "witness_examples": [certificate(e, all_wit[e]) for e in sorted(all_wit)[:5]],
                "removable_edge_min_slack_example": removal}
    if u == 120 and first_hit is None:
        first_hit = (labels, [certificate(e, all_wit[e]) for e in sorted(edges)])
    if idx % 50 == 0:
        print("processed", idx, "best (unrestricted,factor)", best_rank, flush=True)

print("positivity status: orbits", dict(status), "labeled choices", dict(status_weight))
print("minimum P over ten-sets: orbits", sorted(minimum_hist.items()))
print("(factor-supported edges, unrestricted witness edges): (orbits, labeled choices)")
for key in sorted(hist):
    print(key, (hist[key], weighted[key]))
print("best extendable representative (19 denotes infinity):", best)
print("first unrestricted-only example:", extra_example)
print("first positivity failure:", first_bad)
print("minimum certified slack for the chosen removable edge across nonminimal extendable reps:", margin_floor)
print("counterexample, with all edge certificates if found:", first_hit)
```
