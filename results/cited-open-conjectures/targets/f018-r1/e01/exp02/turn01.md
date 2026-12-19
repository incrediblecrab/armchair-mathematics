```python
from itertools import product
from math import comb
from fractions import Fraction
import numpy as np

def expand(powers, factors):
    dim = len(factors[0][0])
    g = np.ones((1,) * dim, dtype=object)
    for power, terms in zip(powers, factors):
        growth = tuple(map(max, zip(*terms)))
        for _ in range(power):
            out = np.zeros(tuple(n + v for n, v in zip(g.shape, growth)), dtype=object)
            for term in terms:
                sl = tuple(slice(v, v + n) for v, n in zip(term, g.shape))
                out[sl] += g
            g = out
    return g

# Exponent order (A,B,H) for G; order (A,B,C,H) for the Ptolemy numerator.
reduced = [
    [(0,0,0), (1,0,0), (0,1,0)],
    [(0,0,1), (1,0,1), (0,1,0)],
    [(1,0,1), (0,1,0), (0,0,0)],
]
raw = [
    [(1,0,0,0), (0,1,0,0), (0,0,1,0)],
    [(1,0,0,1), (0,0,1,1), (0,1,0,0), (0,1,1,0)],
    [(1,0,0,1), (0,1,0,0), (0,1,1,0), (0,0,1,0), (0,0,2,0)],
    [(0,0,0,0), (0,0,1,0)],
]

def coeff(g, ijk, ell, A, B, C, H):
    i,j,k = ijk
    N, K = j+k+ell-H, C-i-j-k+A+B
    if not (0 <= K <= N and all(0 <= v < n for v,n in zip((A,B,H),g.shape))):
        return 0
    return g[A,B,H] * comb(N,K)

def lift_hit(g, ijk, axis, center):
    i,j,k = ijk
    A,B,H = center
    ell = 1
    while True:
        K = (j+k+ell-H)//2 if axis != 2 else 0
        C = i+j+k-A-B+K
        vals = tuple(coeff(g, ijk, ell, A+s*(axis==0), B+s*(axis==1),
                           C, H+s*(axis==2)) for s in (-1,0,1))
        if vals[1]**2 < vals[0]*vals[2]:
            print("COUNTEREXAMPLE: (i,j,k,l), Laurent center (a,b,c,d), axis, triple, minor:",
                  (*ijk,ell), (A-i-k,B-i-j,C-j-k,H-j-k-ell), "abd"[axis],
                  vals, vals[1]**2-vals[0]*vals[2])
            return
        ell *= 2

grid = (4,8,16)
totals = [[0,0,0] for _ in range(3)]  # positive-neighbor minors, equalities, negatives
best = [None]*3
ncoeff = 0

for ijk in product(grid, repeat=3):
    i,j,k = ijk
    g = expand(ijk, reduced)
    assert g.sum() == 3**(i+j+k)
    ncoeff += np.count_nonzero(g)

    if ijk == (4,4,4):
        ell = 3
        f = expand((*ijk,ell), raw)
        assert f.sum() == 3**i * 4**j * 5**k * 2**ell
        for A,B,C,H in np.ndindex(f.shape):
            assert f[A,B,C,H] == coeff(g,ijk,ell,A,B,C,H)
        print("Direct four-variable check:", (*ijk,ell), f.size, "entries agree")

    local_ratios = []
    for axis in range(3):
        v = np.moveaxis(g,axis,0)
        left, mid, right = v[:-2], v[1:-1], v[2:]
        den, num = left*right, mid*mid
        idx = np.nonzero(den)  # includes zero middles; all omitted minors are nonnegative
        totals[axis][0] += len(idx[0])
        totals[axis][1] += np.count_nonzero(num[idx] == den[idx])
        totals[axis][2] += np.count_nonzero(num[idx] < den[idx])
        pmin, qmin, where = None, None, None
        for pos, p, q in zip(zip(*idx),num[idx],den[idx]):
            if pmin is None or p*qmin < pmin*q:
                pmin,qmin,where = p,q,pos
        ratio = Fraction(pmin,qmin)
        local_ratios.append(str(ratio))
        u = list(map(int,where))
        center = u[1:]
        center.insert(axis,u[0]+1)
        vals = tuple(v[(u[0]+s,*u[1:])] for s in range(3))
        if best[axis] is None or ratio < best[axis][0]:
            best[axis] = ratio,ijk,tuple(center),vals
        if ratio < 1:
            lift_hit(g,ijk,axis,center)
            raise SystemExit
    if i == j == k:
        print("Equal powers:", ijk, "least ratios in (a,b,d):", *local_ratios)

print("Grid triples:", len(grid)**3, "nonzero G coefficients:", ncoeff)
for axis in range(3):
    print("abd"[axis], "(tested,equalities,negative):", totals[axis],
          "least ratio, powers, (A,B,H), G triple:", best[axis])
```
