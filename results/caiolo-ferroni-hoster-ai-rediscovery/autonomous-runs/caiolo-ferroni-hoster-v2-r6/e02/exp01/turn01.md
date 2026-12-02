```python
from itertools import product
from math import comb
import numpy as np
import sympy as sp

n = 9
shape = (3,) * n

def rank(t):
    if 0 not in t:
        return n  # Every full transversal is unbalanced for gains 2,...,m+1.
    start = t.index(0)
    r = sum(a != 0 for a in t)
    doubled = False
    for step in range(1, n + 1):
        a = t[(start + step) % n]
        if a == 0:
            r += doubled
            doubled = False
        elif a == 2:
            doubled = True
    return r

R = np.fromiter((rank(t) for t in product(range(3), repeat=n)),
                dtype=np.int8).reshape(shape)
flat = np.ones(shape, dtype=bool)
for axis in range(n):
    r, f = R.swapaxes(0, axis), flat.swapaxes(0, axis)
    f[:2] &= r[:2] < r[1:]
layers = [flat & (R == j) for j in range(n + 1)]
print("Flat occupancy types by rank:", [int(v.sum()) for v in layers])

def flags(m):
    # For a fixed rank set ending at j<=8, a flag can be encoded by an
    # ordered independent j-tuple. All partial zeta sums are nonnegative.
    assert (n * m)**8 < 2**63
    counts = [0] * 256
    counts[0] = 1

    def extend(mask, last, below):
        for j in range(last + 1, n):
            new = mask | (1 << (j - 1))
            v = below * layers[j]
            # For a fixed upper singleton exactly one lower singleton fits;
            # for a full edge all m do. Tensor the one-edge containment sums.
            for axis in range(n):
                b = v.swapaxes(0, axis)
                b[2] += m * b[1] + b[0]
                b[1] += b[0]
            counts[new] = int(v.flat[-1])
            extend(new, j, v)

    extend(0, 0, np.ones(shape, dtype=np.int64))
    return counts

def gamma(f):
    beta = f.copy()
    for i in range(8):
        bit = 1 << i
        for t in range(256):
            if t & bit:
                beta[t] -= beta[t ^ bit]
    g = [0] * 5
    for s in range(128):
        if not s & (s << 1):
            g[s.bit_count()] += beta[255 ^ s]
    return g

def subset_chains(j, mask):
    c = 1
    for i in range(7, 0, -1):
        if mask & (1 << (i - 1)):
            c *= comb(j, i)
            j = i
    return c

df = [0] * 128 + [subset_chains(9, u) - 9 * subset_chains(8, u)
                   for u in range(128)]
D = gamma(df)
assert D[0] == -1
print("One-tightening gamma correction (ascending):", D)

y, k = sp.symbols("y k")
def poly(v):
    return sum(c*y**i for i, c in enumerate(v))

for m in (2, 3, 8):
    f = flags(m)
    A = gamma(f)
    N = m**8
    print("\nm =", m, "k range = [0,", N, "]")
    print("Flat counts:", [1] + [f[1 << i] for i in range(8)] + [1])
    print("G_0 ascending:", A)
    print("G_max ascending:", [a + N*d for a,d in zip(A,D)])
    a, d = poly(A), poly(D)
    gcd = sp.Poly(sp.gcd(a,d), y).monic()
    print("Persistent monic gcd:", gcd.as_expr())
    pencil = sp.div(a, gcd.as_expr(), y)[0] + k*sp.div(d, gcd.as_expr(), y)[0]
    p = sp.Poly(pencil, y)
    walls = set()
    for name, expr in (("discriminant", sp.discriminant(p.as_expr(), y)),
                       ("leading coefficient", p.LC()), ("constant", p.TC())):
        w = sp.Poly(expr, k)
        assert not w.is_zero
        intervals = w.intervals(inf=0, sup=N, eps=sp.Rational(1, 100000))
        print(name, "degree", w.degree(), "isolators in range:", intervals)
        for (lo, hi), mult in intervals:
            walls.update(range(max(0, int(sp.floor(lo))-1),
                               min(N, int(sp.ceiling(hi))+1)+1))
    anchors = sorted({0, N} | walls)
    samples = sorted(set(anchors) | {(a+b)//2 for a,b in zip(anchors, anchors[1:]) if b-a > 1})
    for j in samples:
        q = sp.Poly(a + j*d, y)
        s = q.sqf_part()
        print("k, degree, squarefree degree, strictly negative roots, zero root:",
              j, q.degree(), s.degree(),
              s.count_roots(-sp.oo, 0) - int(s.eval(0) == 0), s.eval(0) == 0)
```
