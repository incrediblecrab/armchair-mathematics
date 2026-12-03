```python
from itertools import combinations
from functools import cache
from collections import Counter
import numpy as np

A, D, F = tuple(range(3)), tuple(range(3, 6)), tuple(range(6, 11))
B, I, J, K = tuple(range(11, 14)), tuple(range(14, 18)), tuple(range(18, 21)), tuple(range(21, 24))
L = tuple(range(14))
V = tuple(range(24))
core = set(I + J + K)
perm = list(V)
for t in (A, D, B, J, K):
    for v, w in zip(t, t[1:] + t[:1]):
        perm[v] = w

def allowed(v, w):
    if v < 11 and w < 11:
        return any(v in t and w in t for t in (A, D, F))
    if v in core and w in core:
        return any(v in t and w in t for t in (J, K))
    return True

orbits = []
oid = {}
for v, w in combinations(V, 2):
    if not allowed(v, w) or (v, w) in oid:
        continue
    orbit = set()
    a, b = v, w
    for _ in range(3):
        orbit.add(tuple(sorted((a, b))))
        a, b = perm[a], perm[b]
    h = len(orbits)
    orbits.append(sorted(orbit))
    for e in orbit:
        oid[e] = h

# First branch: a residual witness half containing the compulsory edge 0--14.
# All branches below share the same necessary complementary-half test.
eligible = [v for v in V if v != 0 and v not in I]
raw = kept = 0
for rest in combinations(eligible, 10):
    raw += 1
    kept += len(set(rest).intersection((1, 2) + B)) <= 1
print("allowed edge orbits; twin-pruned and further-pruned witness halves:",
      len(orbits), raw, kept)

# Every half consisting of core plus two vertices of L is unmatchable:
# removing the two vertices leaves six odd shores. Thus every complementary
# 12-subset of L must have zero perfect matchings. All orbit variables outside
# L can be eliminated from this test. Setting them all present maximizes degrees.
def local_assignments(t):
    es = [e for e in combinations(L, 2) if e in oid and any(v in t for v in e)]
    ids = sorted({oid[e] for e in es})
    inc = [[1 << ids.index(oid[e]) for e in es if v in e] for v in t]
    out = []
    for m in range(1 << len(ids)):
        if all(sum(bool(m & b) for b in row) >= 4 for row in inc):
            out.append(sum(1 << h for i, h in enumerate(ids) if m >> i & 1))
    return out

aa, dd, ff = map(local_assignments, (A, D, F))
print("degree-feasible local orbit assignments on the two triples and five-shore:",
      len(aa), len(dd), len(ff))
N = len(ff)
orbit_vector = {}
for e, h in oid.items():
    if max(e) < 14 and any(v in F for v in e):
        orbit_vector[h] = np.array([bool(g & (1 << h)) for g in ff], dtype=np.int32)

bb = 1 << oid[B[:2]]
pairs = list(combinations(L, 2))
fullL = (1 << 14) - 1
hist = Counter()
best = None
best_record = None
for ga in aa:
    for gd in dd:
        for gb in (0, bb):
            fixed = ga | gd | gb
            adj = [[] for _ in L]
            degB = {b: np.zeros(N, dtype=np.int32) for b in B}
            for e in pairs:
                h = oid.get(e)
                if h is None:
                    continue
                x, y = e
                if h in orbit_vector:
                    val = orbit_vector[h]
                elif fixed & (1 << h):
                    val = None  # identically present
                else:
                    continue
                adj[x].append((1 << y, val))
                for b in e:
                    if b in degB:
                        degB[b] += 1 if val is None else val
            feasible = np.logical_and.reduce([d >= 4 for d in degB.values()])
            assert feasible.all()  # Each barrier vertex sees >=2 vertices in each U-triple.

            @cache
            def P(s):
                if not s:
                    return np.ones(N, dtype=np.int32)
                low = s & -s
                r = s ^ low
                out = np.zeros(N, dtype=np.int32)
                for bit, val in adj[low.bit_length() - 1]:
                    if r & bit:
                        child = P(r ^ bit)
                        out += child if val is None else child * val
                return out

            counts = np.stack([P(fullL ^ (1 << x) ^ (1 << y)) for x, y in pairs])
            P.cache_clear()
            bad_pairs = np.count_nonzero(counts, axis=0)
            totals = counts.sum(axis=0)
            hist.update(map(int, bad_pairs))
            j = int(np.lexsort((totals, bad_pairs))[0])
            key = int(bad_pairs[j]), int(totals[j])
            if best is None or key < best:
                best = key
                best_record = fixed | ff[j], counts[:, j].copy()

print("histogram: asymmetric complementary pairs among the 91 tested -> projections:",
      sorted(hist.items()))
print("projections tested, survivors:", sum(hist.values()), hist[0])
print("minimum (asymmetric pairs, total six-matchings on L), lexicographically:", best)
g, c = best_record
if c.any():
    outside = sum(1 << h for h, orb in enumerate(orbits) if max(orb[0]) >= 14)
    graph = g | outside
    edges = [e for e, h in oid.items() if graph >> h & 1]
    nbr = [sum(1 << w for w in V if tuple(sorted((v, w))) in edges) for v in V]
    idx = int(np.flatnonzero(c)[0])
    x, y = pairs[idx]
    s = fullL ^ (1 << x) ^ (1 << y)
    sc = ((1 << 24) - 1) ^ s

    @cache
    def exact(q):
        if not q:
            return 1
        low = q & -q
        r = q ^ low
        cand = nbr[low.bit_length() - 1] & r
        total = 0
        while cand:
            z = cand & -cand
            total += exact(r ^ z)
            cand ^= z
        return total

    assert exact(s) == int(c[idx]) and exact(sc) == 0
    print("extremal example: all allowed edges outside G[L] present; inside G[L] omit",
          [orbits[h][0] for h in range(len(orbits))
           if max(orbits[h][0]) < 14 and not g >> h & 1], "(orbit representatives)")
    print("delta; omitted pair L\\S; P(S),P(Sc):",
          min(m.bit_count() for m in nbr), (x, y), exact(s), exact(sc))
```
