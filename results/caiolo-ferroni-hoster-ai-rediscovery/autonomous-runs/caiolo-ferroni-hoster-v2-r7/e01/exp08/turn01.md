```python
from functools import cache
from itertools import product
from math import comb
import numpy as np
import sympy as sp

types = sorted(product(range(4), range(3), range(3)), key=sum)
r = list(map(sum, types))

@cache
def gaussian(q, a, b):
    if b == 0 or b == a:
        return 1
    return gaussian(q, a-1, b-1) + q**b * gaussian(q, a-1, b)

@cache
def extensions(q):
    rows = [[] for _ in types]
    for s, (c,i,j) in enumerate(types):
        for t, (C,I,J) in enumerate(types):
            if s != t and c <= C and i <= I and j <= J:
                z = gaussian(q, 3-c, C-c) * q**((3-C)*(I-i+J-j))
                rows[s].append((t, z, i == 0 and I == 1, j == 0 and J == 1))
    return rows

@cache
def gamma(q, m, n):
    # T = (Z^rev)^sgn, U = Z^sgn. The dual kernel is T^{-1} U.
    # Thus V H* = T, where V = (x T - U)/(x-1) has unit diagonal.
    h = [None] * len(types)
    for s in reversed(range(len(types))):
        k = 7-r[s]
        p = [0]*k + [(-1)**k]  # T[s,top]; there is exactly one top flat
        for t, z, choose_a, choose_b in extensions(q)[s]:
            d = r[t]-r[s]
            w = (-1)**d * z * (m if choose_a else 1) * (n if choose_b else 1)
            for e, v in enumerate(h[t]):
                for j in range(e, e+d+1):
                    p[j] -= w*v
        h[s] = p
    p = h[0][:]
    g = []
    for k in range(4):
        g.append(p[k])
        for j in range(7-2*k):
            p[k+j] -= g[k]*comb(6-2*k, j)
    assert not any(p)
    return tuple(g)

def disc(a,b,c,d):
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

y = sp.Symbol("y")
for q in (2,3,5,7,11,31,101,1009,1000003):
    g = gamma(q, 2, q+1)
    G = sp.Poly.from_list(g[::-1], y)
    print("asymmetric", q, "Sturm roots in (-inf,0):", G.count_roots(-sp.oo, 0),
          "disc sign:", sp.sign(disc(*g)))
    if q <= 3 or disc(*g) <= 0:
        print("  gamma ascending:", g, "discriminant:", disc(*g))

# Attempt a single certificate for ALL q,m,n.
# Put m=(2+(q+1)u)/(1+u), n=(2+(q+1)v)/(1+v).
# By separate affinity, (1+u)(1+v)G is the sum of the four corner
# cubics with weights 1,u,v,uv. The discriminant has bidegree (4,4).
# Encode u^i v^j by index i+5j; no collision occurs in a quartic product.
def mul4(a,b,c,d):
    return np.convolve(np.convolve(a,b), np.convolve(c,d))

rows = []
for q in range(2,72):
    lo, mid, hi = gamma(q,2,2), gamma(q,2,q+1), gamma(q,q+1,q+1)
    a,b,c,d = [np.array([l,m,0,0,0,m,h], dtype=object)
               for l,m,h in zip(lo,mid,hi)]
    D = (mul4(b,b,c,c) - 4*mul4(a,c,c,c) - 4*mul4(b,b,b,d)
         - 27*mul4(a,a,d,d) + 18*mul4(a,b,c,d))
    rows.append(list(D) + list(lo) + list(mid) + list(hi))

# Along a flag the Gaussian factors contribute degree <= 3 in q, graph
# lifts <= 12, and direction choices <= 2. Hence deg_q(G_corner)<=17
# and deg_q(D)<=68. Forward differences give exact Newton coefficients.
def newton(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a,b in zip(values, values[1:])]
    return out

cols = [newton(list(col)) for col in zip(*rows)]
assert all(c[69] == 0 for c in cols[:25])
assert all(not any(c[18:]) for c in cols[25:])
for label, block in (("asymmetric discriminant", [cols[4]]),
                     ("all 25 discriminant coefficients", cols[:25]),
                     ("all 12 corner gamma coefficients", cols[25:])):
    neg = [(j,k) for j,c in enumerate(block) for k,v in enumerate(c) if v < 0]
    print(label, "negative Newton coefficients:", len(neg),
          "first negative indices:", neg[:12],
          "minimum order-zero coefficient:", min(c[0] for c in block),
          "degree range:", (min(max(k for k,v in enumerate(c) if v) for c in block),
                            max(max(k for k,v in enumerate(c) if v) for c in block)))
```
