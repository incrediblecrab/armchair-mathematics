```python
from itertools import combinations, permutations
from fractions import Fraction
from collections import Counter
import numpy as np
from scipy.sparse import csr_matrix

V = range(6)
triples = list(combinations(V, 3))
points = [sum(1 << i for i in t) for t in triples]
base = sum(1 << v for v in range(1, 64) if v.bit_count() <= 2)

# Each column of perm_bit describes one coordinate permutation on the 20 triples.
perm_bit = np.array([
    [1 << triples.index(tuple(sorted(p[i] for i in t))) for t in triples]
    for p in permutations(V)
], dtype=np.int32).T

def half_lookup(bits):
    a = np.zeros((1024, 720), dtype=np.int32)
    for m in range(1, 1024):
        b = m & -m
        a[m] = a[m ^ b] | bits[b.bit_length() - 1]
    return a

lo, hi = half_lookup(perm_bit[:10]), half_lookup(perm_bit[10:])
owner = np.full(1 << 20, -1, dtype=np.int32)
reps = []
for m in range(1 << 20):
    if owner[m] < 0:
        owner[lo[m & 1023] | hi[m >> 10]] = len(reps)
        reps.append(m)
assert len(reps) == 2136 and owner.min() == 0
orbit_sizes = np.bincount(owner)
assert sum(map(int, orbit_sizes)) == 1 << 20

# Enumerate each ambient subspace by its unique reduced row echelon basis.
def subspaces(k):
    for piv in combinations(V, k):
        free = [(a, j) for a, i in enumerate(piv) for j in V if j > i and j not in piv]
        for m in range(1 << len(free)):
            rows = [1 << i for i in piv]
            for b, (a, j) in enumerate(free):
                if m & (1 << b):
                    rows[a] |= 1 << j
            elements = [0]
            for row in rows:
                elements += [v ^ row for v in elements]
            yield sum(1 << v for v in elements)

spaces = [list(subspaces(k)) for k in range(7)]
n = list(map(len, spaces))
assert n == [1, 63, 651, 1395, 651, 63, 1]
assert len(set().union(*spaces)) == 2825
ws = [np.array(s, dtype=np.uint64) for s in spaces]
inc = {(k,j): csr_matrix((ws[k][:, None] & ws[j]) == ws[j], dtype=np.int64)
       for k in range(1, 7) for j in range(k)}
basecnt = [np.array([(w & base).bit_count() for w in s], dtype=np.int64) for s in spaces]
tm = [np.array([sum(1 << i for i, v in enumerate(points) if (w >> v) & 1)
                for w in s], dtype=np.int32) for s in spaces]
pc = np.array([m.bit_count() for m in range(1024)], dtype=np.int64)
mu = [(-1)**d * 2**(d*(d-1)//2) for d in range(7)]

results = []
for start in range(0, len(reps), 32):
    m = np.array(reps[start:start+32], dtype=np.int32)
    B = len(m)
    subset_counts, flat, F = [], [], []
    for k in range(7):
        a = tm[k][:, None] & m
        card = basecnt[k][:, None] + pc[a & 1023] + pc[a >> 10]
        subset_counts.append(np.left_shift(np.int64(1), card))
        # Mobius inversion counts subsets of X having span exactly W.
        span_count = subset_counts[k].copy()
        for j in range(k):
            span_count += mu[k-j] * (inc[k,j] @ subset_counts[j])
        assert span_count.min() >= 0
        flat.append(span_count > 0)

        f = np.zeros((n[k], k+1, B), dtype=np.int64)
        if k == 0:
            f[:] = 1
        for j in range(k):
            d = k-j
            q = (inc[k,j] @ F[j].reshape(n[j], -1)).reshape(n[k], j+1, B)
            if d % 2 == 0:
                q = -q
            for shift in range(d+1):  # Proposition 4.6
                f[:, shift:shift+j+1] += q
        F.append(f * flat[k][:, None, :])
    H = np.zeros((7, B), dtype=np.int64)
    for j in range(7):  # Proposition 4.7
        H[6-j:] += (-1)**(6-j) * F[j].sum(axis=0)
    assert np.all(H[6] == 0) and np.array_equal(H[:6], H[5::-1])
    counts = [a.sum(axis=0) for a in flat]
    for c in range(B):
        h = tuple(map(int, H[:6, c]))
        g0 = h[0]
        g1 = h[1] - 5*g0
        g2 = h[2] - 10*g0 - 3*g1
        assert min(g0,g1,g2) > 0
        D = g1*g1 - 4*g0*g2
        results.append((Fraction(4*g0*g2, g1*g1), (g0,g1,g2), h, D,
                        tuple(int(counts[j][c]) for j in range(7))))

def describe(i):
    m = reps[i]
    T = [''.join(str(v+1) for v in t) for j,t in enumerate(triples) if m >> j & 1]
    ratio, g, h, D, flats = results[i]
    print('T', T, 'orbit_size', int(orbit_sizes[i]), 'flats', flats,
          'g', g, 'H_ascending', h, 'D', D, 'ratio', ratio)

ratios = [r[0] for r in results]
best, worst = max(ratios), min(ratios)
print('orbits', len(results), 'D signs', Counter((r[3]>0)-(r[3]<0) for r in results))
print('Maximum, number attaining:', best, ratios.count(best))
describe(ratios.index(best))
print('Minimum:', worst)
describe(ratios.index(worst))
print('Empty and complete:')
describe(0)
describe(len(reps)-1)
print('Minimum of -16G(-1/4):', min(4*b-16*a-c for _,(a,b,c),*rest in results))
print('k : orbit count, min/max ratio (rounded for trend only)')
for k in range(21):
    vals = [r for m,r in zip(reps,ratios) if m.bit_count()==k]
    print(k, len(vals), round(float(min(vals)),6), round(float(max(vals)),6))
edges = {(i, int(owner[m | (1 << j)])) for i,m in enumerate(reps)
         for j in range(20) if not m & (1 << j)}
print('Ratio change on distinct one-triple orbit transitions:',
      Counter((ratios[j]>ratios[i])-(ratios[j]<ratios[i]) for i,j in edges))
```
