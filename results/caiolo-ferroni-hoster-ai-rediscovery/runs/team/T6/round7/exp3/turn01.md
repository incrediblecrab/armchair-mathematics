```python
from itertools import combinations, permutations
from collections import Counter
from fractions import Fraction
from math import comb
import numpy as np
from scipy.sparse import csr_matrix

edges = list(combinations(range(6), 2))
chords = edges[5:]
assert all(i == 0 for i, j in edges[:5])
unit = {e: 1 << k for k, e in enumerate(chords)}
def chord(i, j):
    return unit.get((min(i, j), max(i, j)), 0)

words = np.arange(1024, dtype=np.int32)
parity = np.array([i.bit_count() % 2 for i in range(1024)], dtype=np.uint16)
P = list(permutations(range(6)))
T = np.zeros((720, 1024), dtype=np.uint16)
classes = {}
for k, p in enumerate(P):
    for j, (u, v) in enumerate(chords):
        m = chord(p[u], p[v]) ^ chord(p[0], p[u]) ^ chord(p[0], p[v])
        T[k] |= parity[words & m] << j
    todo, lengths = set(range(6)), []
    while todo:
        i, n = min(todo), 0
        while i in todo:
            todo.remove(i)
            n += 1
            i = p[i]
        lengths.append(n)
    classes.setdefault(tuple(sorted(lengths)), []).append(k)

def canonical(x, y):
    z = x ^ y
    lo = np.minimum(np.minimum(x, y), z)
    hi = np.maximum(np.maximum(x, y), z)
    return lo, hi ^ lo

A, B = np.nonzero((words[:, None] > 0) & (words[:, None] < words)
                  & (words < (words[:, None] ^ words)))
assert len(A) == 174251
fixed_sum = 0
for ks in classes.values():
    k = ks[0]
    lo, mid = canonical(T[k, A], T[k, B])
    fixed_sum += len(ks) * int(np.count_nonzero((lo == A) & (mid == B)))

seen = np.zeros((1024, 1024), dtype=bool)
reps = []
for a, b in zip(A.tolist(), B.tolist()):
    if seen[a, b]:
        continue
    lo, mid = canonical(T[:, a], T[:, b])
    assert not seen[lo, mid].any()
    size = len(np.unique((lo.astype(np.int32) << 10) | mid))
    reps.append((a, b, size))
    seen[lo, mid] = True
assert seen.sum() == sum(s for a,b,s in reps) == len(A)
assert len(reps) * 720 == fixed_sum
print("planes, vertex orbits, Burnside numerator:", len(A), len(reps), fixed_sum, flush=True)
print("orbit size histogram:", sorted(Counter(s for a,b,s in reps).items()), flush=True)

N = 1 << 15
mask = np.arange(N, dtype=np.int32)
pc = np.array([i.bit_count() for i in range(N)], dtype=np.int32)
sign = 1 - 2*(pc % 2)
boundary = np.zeros(N, dtype=np.uint8)
for k,(u,v) in enumerate(edges):
    bit = 1 << k
    boundary[bit:2*bit] = boundary[:bit] ^ (((1 << u) | (1 << v)) >> 1)
cycle = boundary == 0
lg = np.array([i.bit_length()-1 for i in range(257)], dtype=np.int32)
stable = [s for s in range(32) if not (s & (s << 1))]

def gamma(a, b):
    # Subset zeta transform counts kernel vectors supported inside each X.
    cnt = (cycle & (parity[(mask >> 5) & a] == 0)
                 & (parity[(mask >> 5) & b] == 0)).astype(np.int32)
    assert cnt.sum() == 256
    for j in range(15):
        v = cnt.reshape(-1, 2, 1 << j)
        v[:, 1] += v[:, 0]
    null = lg[cnt]
    assert np.all((1 << null) == cnt)
    rank = pc - null
    flat = np.ones(N, dtype=bool)
    for j in range(15):
        v = rank.reshape(-1, 2, 1 << j)
        flat.reshape(v.shape)[:, 0] &= v[:, 0] < v[:, 1]
    levels = [mask[flat & (rank == j)] for j in range(8)]
    assert list(map(len, (levels[0], levels[1], levels[7]))) == [1, 15, 1]

    # D[j][F,S] counts chains ending at F with internal ranks exactly S.
    D = [None]
    for j in range(1, 8):
        U = levels[j]
        row = np.ones((len(U), 1 << (j-1)), dtype=np.int64)
        for k in range(1, j):
            L = levels[k]
            inc = csr_matrix((U[:, None] & L) == L)
            row[:, (1 << (k-1)):(1 << k)] = inc @ D[k]
        D.append(row)
    f = D[7][0]
    h = f.copy()
    for j in range(6):
        v = h.reshape(-1, 2, 1 << j)
        v[:, 1] -= v[:, 0]
    assert min(h) >= 0 and h.sum() == f[-1] and h[0] == 1
    g = tuple(sum(int(h[63 ^ s]) for s in stable if s.bit_count() == j)
              for j in range(4))
    assert g[0] == -int(sign[rank == 7].sum())
    return g

def discriminant(g):
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*d*b**3 - 27*a*a*d*d + 18*a*b*c*d

def H(g):
    return tuple(sum(g[j]*comb(6-2*j, k-j) for j in range(4) if j <= k <= 6-j)
                 for k in range(7))

def bits(a):
    return ''.join(str((a >> i) & 1) for i in range(10))

records = []
for a,b,size in reps:
    g = gamma(a,b)
    delta = discriminant(g)
    records.append((a,b,size,g,delta))
    if delta <= 0 or min(g) <= 0:
        import sympy as sp
        t = sp.Symbol('t')
        poly = sp.Poly(sum(v*t**j for j,v in enumerate(g)), t)
        print("exception: rows, gamma, H ascending, delta, isolating intervals:",
              bits(a), bits(b), g, H(g), delta, poly.intervals(), flush=True)

print("distinct Gamma polynomials:", len({r[3] for r in records}))
print("positive coefficients and positive discriminant (orbits, planes):",
      sum(min(g)>0 and d>0 for a,b,s,g,d in records),
      sum(s for a,b,s,g,d in records if min(g)>0 and d>0))
print("gamma coefficient ranges:", [(min(r[3][j] for r in records),
                                       max(r[3][j] for r in records)) for j in range(4)])
for name, key in [
        ("smallest discriminant", lambda r:r[4]),
        ("smallest discriminant/(b*c)^2",
         lambda r:Fraction(r[4], (r[3][1]*r[3][2])**2))]:
    r = min(records, key=key)
    a,b,size,g,d = r
    print(name, key(r), "rows in chord order:", bits(a), bits(b),
          "orbit size:", size, "gamma:", g, "H ascending:", H(g))

# Seek a single pair of rational separators certifying all cubic root counts.
qs = sorted({Fraction(i,j) for i in range(1,17) for j in range(1,33)},
            key=lambda q:(q.numerator+q.denominator, q))
def evaluation(g, q):
    n,m = q.numerator,q.denominator
    a,b,c,d = g
    return a*m**3 - b*n*m*m + c*n*n*m - d*n**3
bounds = {q:(min(evaluation(r[3],q) for r in records),
             max(evaluation(r[3],q) for r in records)) for q in qs}
pair = next(((p,q) for p in qs if bounds[p][1]<0
             for q in qs if q>p and bounds[q][0]>0), None)
if pair:
    for q in pair:
        print("separator magnitude:", q, "range of denominator^3 * Gamma(-q):", bounds[q])
```

