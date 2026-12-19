```python
from itertools import product
from math import comb

w = (1, 2, 1)
pairs = list(product(range(3), repeat=2))

def transfer(r):
    m = r // 2
    # A polynomial's coefficient of z^d occupies digit d in base 2^bits.
    # No carry: for fixed boundary counts, each coefficient counts distinct
    # indexed subsets of at most 5r terms.
    bits = 5*r + 1
    mask = (1 << bits) - 1

    def column(p, q, has_rung):
        poly = 0
        for h in range(3 if has_rung else 1):
            a = (-p[0] - q[0] - h) % 3
            b = (-p[1] - q[1] - h) % 3
            d = sum(q) + h + a + b
            weight = w[q[0]] * w[q[1]] * w[h] * w[a] * w[b]
            poly += weight << (bits*d)
        return poly

    # Column i contains vertices i and i+m. Omit rung (0,m).
    # Closing the two rails swaps them, giving the original r-cycle.
    step = [[column(p, q, True) for q in pairs] for p in pairs]
    poly = 0
    for seed in pairs:
        v = [column(seed, q, False) for q in pairs]
        for _ in range(1, m):
            v = [sum(v[i] * step[i][j] for i in range(9)) for j in range(9)]
        poly += v[pairs.index(seed[::-1])]

    def by_origins(d):
        return tuple(w[z] * ((poly >> (bits*(d-z))) & mask)
                     if d >= z else 0 for z in range(3))
    return by_origins

def direct(r):
    edges = [(i, (i+1) % r) for i in range(r)]
    edges += [(i, i+r//2) for i in range(1, r//2)]
    out = [[0]*3 for _ in range(5*r+1)]
    for x in product(range(3), repeat=len(edges)):
        incident = [0]*r
        for (u, v), c in zip(edges, x):
            incident[u] += c
            incident[v] += c
        a = [(-s) % 3 for s in incident]
        d = sum(x) + sum(a)
        weight = 1 << (x.count(1) + a.count(1))
        for z in range(3):
            out[d+z][z] += weight*w[z]
    return out

print("r | N_3 | N_(3r) by origin count 0,1,2 | full N_(3r) | cycle-matching lower bound")
for r in [*range(4, 22, 2), 24, 32]:
    count = transfer(r)
    if r <= 8:
        exhaustive = direct(r)
        assert all(tuple(row) == count(d) for d, row in enumerate(exhaustive))
    j = (-r) % 4
    ell = (r+j)//4
    # Any ell disjoint cycle edges may be removed, not just edges of one fixed matching.
    lower = (r * comb(r-ell, ell) // (r-ell)) * 4**ell
    parts = count(3*r)
    assert sum(count(3)) == 0 and parts[j] >= lower > 0
    print(r, sum(count(3)), parts, sum(parts), lower, sep=" | ")
```
