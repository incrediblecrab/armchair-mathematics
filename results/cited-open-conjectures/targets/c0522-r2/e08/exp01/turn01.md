```python
from itertools import permutations, combinations
from collections import Counter
from fractions import Fraction
from math import comb
from functools import lru_cache
import numpy as np

# Vertex IDs are zero-based lexicographic ranks of permutations in one-line notation.
V = list(permutations(range(4)))
rank = {p: i for i, p in enumerate(V)}
M = np.array([[rank[tuple(p[j] for j in q)] for q in V] for p in V], dtype=int)
inv = np.argmin(M, axis=1)
assert all(M[g, inv[g]] == M[inv[g], g] == 0 for g in range(24))
P = [g for g, p in enumerate(V) if p[3] == 3]
blocks = [tuple(sorted({g, int(inv[g])})) for g in range(24)
          if g not in P and g <= inv[g]]
Dsets = set()
for n in range(5):
    for chosen in combinations(blocks, n):
        D = tuple(sorted(g for block in chosen for g in block))
        if len(D) <= 4:
            Dsets.add(D)
classes = Counter(min(tuple(sorted(int(M[M[h, g], inv[h]]) for g in D))
                      for h in P) for D in Dsets)
assert sum(classes.values()) == 204 and set(classes) <= Dsets

diff = M[inv[:, None], np.arange(24)]
kind = np.full((24, 24), len(blocks), dtype=np.uint8)
for t, block in enumerate(blocks):
    kind[np.isin(diff, block)] = t
assert np.array_equal(kind, kind.T)
bits = np.uint32(1) << np.arange(24, dtype=np.uint32)
full = np.uint32((1 << 24) - 1)
cosets = {sum(1 << int(M[g, h]) for h in P) for g in range(24)}
assert len(cosets) == 4

# Two 12-bit lookup tables implement every left translation of a subset.
def translation_table(start):
    tab = np.zeros((24, 4096), dtype=np.uint32)
    for j in range(12):
        n = 1 << j
        tab[:, n:2*n] = tab[:, :n] | bits[M[:, start+j], None]
    return tab

lo, hi = translation_table(0), translation_table(12)
def translate(g, x):
    return lo[g, x & 4095] | hi[g, x >> 12]

pc = np.array([i.bit_count() for i in range(4096)], dtype=np.uint8)
weight = (pc[:, None] + pc).ravel()
orbit = np.empty(1 << 24, dtype=np.int32)
orbit[0] = 0
steps, tests, orbit_counts = [], [], []
bit_index = np.zeros(37, dtype=np.uint8)
assert len(set(map(int, bits % 37))) == 24
bit_index[bits % 37] = np.arange(24)

for n in range(2, 13, 2):
    R = np.flatnonzero(weight == n).astype(np.uint32)
    for g in range(1, 24):
        R = R[R <= translate(g, R)]
    ids = np.arange(len(R), dtype=np.int32)
    stab = np.zeros(len(R), dtype=np.uint8)
    for g in range(24):
        T = translate(g, R)
        orbit[T] = ids
        stab += (T == R)
    assert np.all(24 % stab == 0)
    multiplicity = 24 // stab
    assert int(multiplicity.sum()) == comb(24, n)
    orbit_counts.append(len(R))

    X = np.empty((n, len(R)), dtype=np.uint8)
    residual = R.copy()
    for i in range(n):
        lowbit = residual & (~residual + np.uint32(1))
        X[i] = bit_index[lowbit % 37]
        residual ^= lowbit
    assert not residual.any()
    step = []
    for a, b in combinations(range(n), 2):
        if a and n != 12:
            break
        child = orbit[R ^ bits[X[a]] ^ bits[X[b]]]
        typ = kind[X[a], X[b]]
        if a == 0:
            step.append((child, typ))
        if n == 12:
            tests.append((a, b, child, typ))
    steps.append(step)

comp = orbit[full ^ R]
assert np.array_equal(comp[comp], np.arange(len(R)))
is_coset = np.logical_or.reduce([(R & c) == c for c in cosets])
del orbit, weight
print("inverse blocks:", blocks, "P:", P)
print("half-orbit and DP orbit counts (sizes 2,4,...,12):", orbit_counts)
print("conjugacy representatives by |D|:", sorted(Counter(map(len, classes)).items()))
print("coset-containing labeled halves:", int(multiplicity[is_coset].sum()), flush=True)

summary = {}
best_key = best = None
for D, scale in sorted(classes.items()):
    d = len(D)
    s = summary.setdefault(d, dict(total=0, extendable=0, paired_bad=0,
                                   min_half=65535, min_after=65535, coverage=Counter()))
    s["total"] += scale
    allow = np.array([block[0] not in D for block in blocks] + [False])
    p = np.ones(1, dtype=np.uint16)
    for step in steps:
        prev = p
        p = np.zeros(len(step[0][0]), dtype=np.uint16)
        for child, typ in step:
            p += prev[child] * allow[typ]
    # uint16 is exact: even the complete 12-vertex graph has only 10395 matchings.
    assert p.max() <= 10395 and prev.max() <= 945
    opp = p[comp]
    good = p > 0
    assert good.any()
    if np.any(good != (opp > 0)):
        continue
    s["extendable"] += scale
    nbad = int(multiplicity[~good].sum())
    s["paired_bad"] += scale * bool(nbad)
    s["min_half"] = min(s["min_half"], int(p.min()))
    marked = [{}, {}]  # 0 = other half; 1 = half containing an entire coset
    margin, closest = 65535, None

    def witness(i, a, b, child):
        return (hex(int(R[i])), (int(X[a, i]), int(X[b, i])),
                int(p[i]), int(prev[child[i]]), int(opp[i]))

    for a, b, child, typ in tests:
        valid = good & allow[typ]
        through = prev[child]
        assert not np.any(valid & (through > p))
        after = p - through
        small = int(np.min(after, where=valid, initial=65535))
        if small < margin:
            i = int(np.argmax(valid & (after == small)))
            margin, closest = small, witness(i, a, b, child)
        if small == 0:
            hit = valid & (after == 0)
            for c, group in enumerate((~is_coset, is_coset)):
                ii = np.flatnonzero(hit & group)
                if len(ii):
                    tt, jj = np.unique(typ[ii], return_index=True)
                    for t, j in zip(tt, jj):
                        marked[c].setdefault(int(t), witness(int(ii[j]), a, b, child))

    den = int(allow.sum())
    num = len(marked[0].keys() | marked[1].keys())
    signature = (len(marked[1]), len(marked[0]), num, den)
    s["coverage"][signature] += scale
    s["min_after"] = min(s["min_after"], margin)
    key = (Fraction(num, den), -margin)
    if best_key is None or key > best_key:
        best_key = key
        best = dict(D=D, multiplicity=scale, degree=18-d, bad_halves=nbad,
                    coverage=signature, min_after=margin, closest=closest,
                    other=marked[0], coset=marked[1])

assert best is not None
# Independently verify the printed example counts without any orbit reduction.
D = best["D"]
adj = ~np.isin(diff, P + list(D))
@lru_cache(None)
def direct(mask):
    if not mask:
        return 1
    v = (mask & -mask).bit_length() - 1
    rest = mask ^ (1 << v)
    return sum(direct(rest ^ (1 << w)) for w in range(24)
               if rest & (1 << w) and adj[v, w])

for h, (v, w), ps, thru, po in [best["closest"], *best["other"].values(),
                                 *best["coset"].values()]:
    mask = int(h, 16)
    assert adj[v, w] and (direct(mask), direct(mask ^ (1 << v) ^ (1 << w)),
                          direct(int(full) ^ mask)) == (ps, thru, po)

print("coverage key: (#coset-marked, #other-marked, #union, #edge orbits)")
for d, s in sorted(summary.items()):
    print("|D| =", d, s)
print("best fraction:", best_key[0], "best example:", best)
print("witness format: (half mask, edge, p(half), p(half minus endpoints), p(complement))")
```
