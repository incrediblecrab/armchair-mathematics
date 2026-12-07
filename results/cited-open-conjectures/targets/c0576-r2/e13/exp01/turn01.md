```python
from itertools import product
from collections import Counter
import numpy as np

# Bits 0..5: e_i; bits 6..11: e_i+t; bit 12: t.
v = [1 << i for i in range(6)] + [63 ^ (1 << i) for i in range(6)] + [63]
E = (1 << 13) - 1
span = [1] * (E + 1)  # bit x records the vector x in the binary span
rk = [0] * (E + 1)
cl = [0] * (E + 1)
for m in range(E + 1):
    if m:
        b = m & -m
        s = span[m ^ b]
        u = v[b.bit_length() - 1]
        if not (s >> u) & 1:
            h = s
            while h:
                j = h & -h
                s |= 1 << ((j.bit_length() - 1) ^ u)
                h ^= j
        span[m] = s
    rk[m] = span[m].bit_count().bit_length() - 1
    cl[m] = sum(1 << i for i, u in enumerate(v) if (span[m] >> u) & 1)

fl = [m for m in range(E + 1) if cl[m] == m]
idx = {m: i for i, m in enumerate(fl)}
levels = [[m for m in fl if rk[m] == k] for k in range(7)]
perm = [1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 12]
def rot(m):
    return sum(1 << p for i, p in enumerate(perm) if m >> i & 1)

orbits = {tuple(sorted({f, rot(f), rot(rot(f))})) for f in levels[4]}
fixed = [o[0] for o in orbits if len(o) == 1]
assert len(fixed) == 2
quads = sorted(tuple(sorted((f,) + o)) for f in fixed for o in orbits
               if len(o) == 3 and all(cl[x | y] == E for j, x in enumerate((f,) + o)
                                       for y in ((f,) + o)[:j]))

# Gap-two cut: sum_C z(C) <= z(B)+(k-1)z(P), with C the k middle flats.
groups = {}
for p in fl:
    d = rk[p]
    if d > 4:
        continue
    for b in levels[d + 2]:
        if p & ~b:
            continue
        cs = [idx[c] for c in levels[d + 1] if not (p & ~c or c & ~b)]
        groups.setdefault(len(cs), []).append([idx[p], idx[b], *cs])
groups = [np.array(rows, dtype=np.int64) for rows in groups.values()]

def bounds(q):
    lo = np.zeros(len(fl), dtype=np.int64)
    hi = np.array([max(0, rk[m]-1) for m in fl], dtype=np.int64)
    for i, m in enumerate(fl):
        if m == E:
            lo[i] = hi[i] = 7
        elif any(f & ~m == 0 for f in q):
            lo[i] = hi[i] = 4
    while True:
        l, h = lo.copy(), hi.copy()
        for arr in groups:
            p, b, c = arr[:, 0], arr[:, 1], arr[:, 2:]
            k = c.shape[1] - 1
            s = l[c].sum(axis=1)
            np.maximum.at(lo, b, s - k*h[p])
            np.maximum.at(lo, p, (s - h[b] + k-1)//k)
            np.minimum.at(hi, c, (h[b] + k*h[p] - s)[:, None] + l[c])
        if np.any(lo > hi):
            return None
        if np.array_equal(l, lo) and np.array_equal(h, hi):
            return lo, hi

# Nefness implies monotonicity, from [0,B] using the nonnegative point
# masses. In [P,B] the masses can then be taken nonnegative: redistribute
# each rank-one block of the contraction, whose total is nonnegative.
# Applying [P meet F,P join F] to its disjoint pieces yields
# z(P join F)-z(P) >= z(F)-z(P meet F).
# Pack up to four of these demands on [P,E], testing small integer weights.
weights = sorted((w for w in product(range(3), repeat=4) if 1 in w), key=sum)
def anchor_cut(q, lo, hi):
    for p in sorted(fl[:-1], key=lambda x: (rk[x], x)):
        js = [cl[p | f] & ~p for f in q]
        xs = [f & p for f in q]
        incid = {tuple(j >> i & 1 for j in js) for i in range(13) if not p >> i & 1}
        for w in weights:
            mu = max(sum(a*t for a,t in zip(w, row)) for row in incid)
            coeff = mu - sum(a for a,x in zip(w,xs) if x == p)
            excess = 4*sum(w) - 7*mu + coeff*int((lo if coeff >= 0 else hi)[idx[p]])
            excess -= sum(a*int(hi[idx[x]]) for a,x in zip(w,xs) if x != p)
            if excess > 0:
                return p, w, mu, excess
    return None

counts = Counter()
examples = {}
left = []
for q in quads:
    kind = sum(bool(f & (1 << 12)) for f in q)
    lh = bounds(q)
    if lh is None:
        key, cert = "gap2", None
    else:
        cert = anchor_cut(q, *lh)
        key = "anchor" if cert else "unresolved"
        if cert is None:
            left.append(q)
    counts[kind, key] += 1
    examples.setdefault((kind,key), (q,cert))
print("flats by rank:", list(map(len,levels)))
print("pairwise-spanning invariant quadruples:", len(quads))
print("counts by (number containing tip, first exclusion):", sorted(counts.items()))
print("examples (quadruple; anchor, four weights, capacity multiplier, excess):", examples)
print("unresolved:", left)
```
