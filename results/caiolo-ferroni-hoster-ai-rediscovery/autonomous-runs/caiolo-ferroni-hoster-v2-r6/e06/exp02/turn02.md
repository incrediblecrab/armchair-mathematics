```python
from math import comb
from itertools import product, permutations
from fractions import Fraction
import numpy as np

# Compute all four polynomials for arbitrary n_i >= 4, in the basis
# prod_i binom(n_i-4, ell_i). A nonfull block in a flat has at most
# three elements: adding i to the minimizing J costs at most four slots.
# Thus indices 0..3 mean partial counts; 4+ell means full, basis index ell.
edges = (3, 6, 12, 9)
cap = np.minimum(np.arange(8), 4)
expand = np.ix_(cap, cap, cap, cap)
shape = (8,) * 4
zero = (0,) * 4
whole = (slice(4, 8),) * 4
corners = list(product((1, 2), (0, 1)))

# One-coordinate lower-subset summation. A partial c inside a full block
# contributes binom(n_i,c) = sum_ell binom(4,c-ell) binom(n_i-4,ell).
T = [(b, c, comb(b, c)) for b in range(4) for c in range(b + 1)]
T += [(4 + e, c, comb(4, c-e)) for c in range(4) for e in range(c+1)]
T += [(4 + e, 4 + e, 1) for e in range(4)]

def zeta(v):
    for axis in range(4):
        src = np.moveaxis(v, axis, 0)
        dst = np.zeros_like(src)
        for b, c, w in T:
            dst[b] += w * src[c]
        v = np.moveaxis(dst, 0, axis)
    return v

def gamma_basis(a, eps):
    grid = np.indices((5,)*4)
    r = np.full((5,)*4, 9)
    for J in range(16):
        p = 4*J.bit_count() - sum(w for e,w in zip(edges,(a,1,1,1)) if J&e == e)
        p -= eps * int(all(J&e for e in edges))
        np.minimum(r, p + sum(grid[i] for i in range(4) if not J>>i&1), out=r)
    flat = np.ones(r.shape, dtype=bool)
    for i in range(4):
        lo, hi = [slice(None)]*4, [slice(None)]*4
        lo[i], hi[i] = slice(None,-1), slice(1,None)
        flat[tuple(lo)] &= r[tuple(lo)] < r[tuple(hi)]
    r, flat = r[expand], flat[expand]
    base = np.zeros(shape + (1,), dtype=object)
    base[zero + (0,)] = 1
    Z = [zeta(base)]
    # Prop. 4.6: sum lower F* times (-1)^(d+1)(1+...+x^d).
    # At top use Prop. 4.7 to eliminate F*_top: omit x^d.
    for h in range(1,10):
        top = int(h == 9)
        mask = flat & (r == h)
        vals = np.zeros((int(mask.sum()), h+1-top), dtype=object)
        for j in range(h):
            d = h-j
            lower = (-1)**(d+1) * Z[j][mask]
            for k in range(d+1-top):
                vals[:,k:k+j+1] += lower
        layer = np.zeros(shape + (h+1-top,), dtype=object)
        layer[mask] = vals
        if not top:
            Z.append(zeta(layer))
    assert mask.sum() == 4**4 and mask[whole].all()
    rem = layer[whole].copy()
    g = np.zeros((4,)*4+(5,), dtype=object)
    for j in range(5):
        g[...,j] = rem[...,j]
        for k in range(9-2*j):
            rem[...,j+k] -= comb(8-2*j,k)*g[...,j]
    assert not np.any(rem)
    return g

G = {c: gamma_basis(*c) for c in corners}
expected = [(6403,2148263,38237841,90026170,17130271),
            (6387,2140457,38061771,89533110,17022685),
            (6207,2065887,36601414,85892283,16301316),
            (5969,1977851,34928074,81729837,15469816)]
assert [tuple(G[c][zero]) for c in corners] == expected
D = G[2,1] - G[2,0] - G[1,1] + G[1,0]
def specialize(B, n):
    for ni in n:
        B = sum(comb(ni-4,e)*B[e] for e in range(4))
    return B
m = [specialize(D, n)[0] for n in permutations((4,5,7,9))]
assert (min(m), max(m)) == (-43514, -9836)
print("independent recurrence: seed gammas and permutation mixed range agree")
print("mixed coefficient signs (negative,zero,positive) by gamma degree",
      [(int((D[...,j]<0).sum()), int((D[...,j]==0).sum()), int((D[...,j]>0).sum()))
       for j in range(5)])

def summarize(arrays):
    vals = np.concatenate([A.ravel() for A in arrays])
    seeds = [A[zero] for A in arrays]
    sign = 1 if min(vals)>=0 and min(seeds)>0 else -1 if max(vals)<=0 and max(seeds)<0 else 0
    return (sign, (int((vals<0).sum()), int((vals==0).sum()), int((vals>0).sum())),
            (min(seeds),max(seeds)))

print("constant", summarize([B[...,0] for B in G.values()]))
print("leading", summarize([B[...,4] for B in G.values()]))
def probe(t):
    u,v = t.numerator,t.denominator
    return summarize([sum(B[...,j]*u**j*v**(4-j) for j in range(5)) for B in G.values()])

print("dyadic probes: y, uniform sign, (#neg,#zero,#pos), cleared seed range")
for k in range(12,-5,-1):
    t = -Fraction(2)**(-k)
    print(t, probe(t))
```
