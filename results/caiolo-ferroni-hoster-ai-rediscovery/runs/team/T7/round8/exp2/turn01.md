```python
from itertools import product
from math import prod
import numpy as np

n = 7
patterns = list(product(range(3), repeat=n))

def rank(p):
    parent = list(range(n))
    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i
    for i, count in enumerate(p):
        if count:
            parent[root(i)] = root((i + 1) % n)
    vertices, edges = [0]*n, [0]*n
    for i, count in enumerate(p):
        j = root(i)
        vertices[j] += 1
        edges[j] += count
    return sum(map(min, vertices, edges))

ranks = {p: rank(p) for p in patterns}
flat_rank = np.full((3,)*n, -1, dtype=np.int8)
for p, r in ranks.items():
    if all(ranks[p[:i] + (v+1,) + p[i+1:]] > r
           for i, v in enumerate(p) if v < 2):
        flat_rank[p] = r
layers = [flat_rank == r for r in range(8)]
print("Flat patterns by rank:", [int(a.sum()) for a in layers], flush=True)

def gamma(m):
    # Counts already include the choices of singleton labels made so far.
    def extend(a):
        a = a.copy()
        for i, w in enumerate(m):
            z = a.swapaxes(0, i)
            z[2] += z[0] + z[1]
            z[1] += w*z[0]
        return a

    bottom = np.zeros((3,)*n, dtype=np.int64)
    bottom[(0,)*n] = 1
    prefixes = {0: extend(bottom)}
    flags = [1]*64
    for mask in range(1, 64):
        r = mask.bit_length()
        parent = mask ^ (1 << (r-1))
        a = prefixes[parent] * layers[r]
        flags[mask] = int(a.sum())
        if r < 6:
            prefixes[mask] = extend(a)

    beta = flags.copy()
    for i in range(6):
        for s in range(64):
            if s & (1 << i):
                beta[s] -= beta[s ^ (1 << i)]
    assert min(beta) >= 0
    g = [0]*4
    for s in range(32):
        if not (s & (s << 1)):
            g[s.bit_count()] += beta[63 ^ s]

    # Independent constant term: Whitney subset sum, grouped by bundle counts.
    weights = [(1, -w, w-1) for w in m]
    mu = sum(prod(w[v] for w, v in zip(weights, p))
             for p, r in ranks.items() if r == 7)
    assert g[0] == -mu
    return tuple(g)

bits = list(product(range(2), repeat=n))
values = {b: gamma(tuple(2+x for x in b)) for b in bits}
def canonical(b):
    return min(a[i:] + a[:i] for a in (b, b[::-1]) for i in range(n))

coeff = values.copy()
for i in range(n):
    for b in bits:
        if b[i]:
            low = b[:i] + (0,) + b[i+1:]
            coeff[b] = tuple(x-y for x, y in zip(coeff[b], coeff[low]))
assert all(coeff[b] == coeff[canonical(b)] for b in bits)
print("Shifted G coefficients by dihedral orbit (mask: A,B,C,D):")
for b in bits:
    if b == canonical(b):
        print("".join(map(str, b)), *coeff[b])

m = (2, 5, 4, 3, 7, 2, 6)
direct = gamma(m)
interp = tuple(sum(coeff[b][j]*prod(w-2 for w, bit in zip(m, b) if bit)
                   for b in bits) for j in range(4))
assert interp == direct
print("Off-grid flag check:", m, direct)
```
