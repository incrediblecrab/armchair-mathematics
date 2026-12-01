```python
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb, factorial, prod

import numpy as np
import sympy as sp

pairs = (3, 12, 48, 192)  # A, B, C, D in bit order
exceptional = {pairs[i] | pairs[j] for i, j in ((0,1),(0,2),(0,3),(1,2),(1,3))}
vr = np.array([min(4, t.bit_count()) - int(t in exceptional) for t in range(256)])
placements = ((0,1),(0,2),(4,5),(4,6),(0,4),(4,0))
bits = 96
B = 1 << bits
z = sp.Symbol("z")

def dual_chow(m):
    n, R = sum(m), sum(m) - 4
    shape = tuple(v + 1 for v in m)
    s = np.indices(shape)
    T = sum((s[i] < m[i]).astype(int) << i for i in range(8))
    rank = s.sum(axis=0) - 4 + vr[T]
    flat = np.ones(shape, dtype=bool)
    for i in range(8):
        r = np.moveaxis(rank, i, 0)
        np.moveaxis(flat, i, 0)[:-1] &= r[1:] > r[:-1]
    layers = [np.flatnonzero(flat & (rank == j)) for j in range(R + 1)]
    assert layers[0].tolist() == [0] and layers[-1].tolist() == [rank.size - 1]

    # Evaluate Prop. 4.6 at B with arbitrary-precision integers.
    F = np.zeros(rank.size, dtype=object)
    F[0] = 1
    kernel = [-((-1)**d) * ((B**(d+1)-1)//(B-1)) for d in range(R+1)]
    H = xH = 0
    for j, layer in enumerate(layers):
        weighted = np.zeros(shape, dtype=object)
        weighted.ravel()[layer] = F[layer]
        # Along each axis take v[t] -> sum_u binom(t,u) v[u].
        for i, length in enumerate(m):
            line = np.moveaxis(weighted, i, 0)
            for q in range(1, length + 1):
                line[q:] += line[q-1:-1].copy()
        w = weighted.ravel()
        for k in range(j + 1, R + 1):
            ids = layers[k]
            F[ids] += w[ids] * kernel[k-j]
        term = (-1)**(R-j) * w[-1]
        H += term << (bits * (R-j))
        xH += term
    assert H > 0 and xH == B * H  # both forms of Prop. 4.7

    # Thm. 4.9: H(1) <= 2^(R-1) times the number of maximal chains.
    # A maximal chain is determined by its distinct least-new-element labels.
    assert factorial(n) * 2**(R-1) < B
    h = tuple((H >> (bits*i)) & (B-1) for i in range(R))
    assert H >> (bits*R) == 0 and h == h[::-1]
    mob = sum((-1)**int(sum(a)) * prod(comb(v,int(t)) for v,t in zip(m,a))
              for a in zip(*np.where(rank == R)))
    assert h[0] == (-1)**R * mob > 0

    rem = list(h)
    g = []
    for j in range((R-1)//2 + 1):
        c = rem[j]
        g.append(c)
        for k in range(R - 2*j):
            rem[j+k] -= c * comb(R-1-2*j, k)
    assert not any(rem) and min(g) >= 0
    while g[-1] == 0:
        g.pop()
    return h, tuple(g)

def sturm(g):
    p = sp.Poly(list(reversed(g)), z, domain=sp.QQ)
    rows = []
    for f, mult in p.sqf_list()[1]:
        chain = f.sturm()
        def variations(values):
            signs = [1 if v > 0 else -1 for v in values if v != 0]
            return sum(a != b for a,b in zip(signs, signs[1:]))
        left = variations([q.LC()*(-1)**q.degree() for q in chain])
        zero = variations([q.nth(0) for q in chain])
        right = variations([q.LC() for q in chain])
        rows.append((int(mult), int(f.degree()), left, zero, right))
    return tuple(rows)

records = []
weakest = None
for a,b in combinations_with_replacement((2,3,5,8), 2):
    group = []
    for i,j in placements[:5 if a == b else 6]:
        m = [1]*8
        m[i], m[j] = a,b
        m = tuple(m)
        h,g = dual_chow(m)
        rows = sturm(g)
        deg = len(g)-1
        rec = (m,h,g,rows)
        records.append(rec)
        group.append(rec)
        if sum(mult*(left-zero) for mult,d,left,zero,right in rows) != deg:
            print("NONNEGATIVE-ROOT TEST FAILED: m,H,G,Sturm =", rec, flush=True)
        for k in range(1,deg):
            if g[k-1]*g[k+1]:
                ratio = Fraction(g[k]**2 * comb(deg,k-1)*comb(deg,k+1),
                                 g[k-1]*g[k+1] * comb(deg,k)**2)
                if weakest is None or ratio < weakest[0]:
                    weakest = (ratio,k,rec)
    print("lengths", (a,b), "cases", len(group), "distinct H",
          len({h for m,h,g,rows in group}), "Sturm (mult,degree,V-,V0,V+) -> cases",
          dict(Counter(rows for m,h,g,rows in group)), flush=True)

assert len(records) == 56
print("minimum normalized Newton ratio, index, (m,H,G,Sturm):", weakest)
print("unequal cross-class examples (ascending coefficients):")
for rec in records:
    m = rec[0]
    if (m[0],m[4]) in ((2,8),(8,2)):
        print(rec)
print("total distinct H:", len({h for m,h,g,rows in records}))
```
