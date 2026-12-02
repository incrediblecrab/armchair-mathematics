```python
from itertools import product, accumulate
from math import comb
from collections import Counter
import numpy as np

# Index each flag by its rank set, a six-bit mask. Splitting each rank
# increment between two blocks computes flags of their direct sum.
ranks = [tuple(i + 1 for i in range(6) if s >> i & 1) for s in range(64)]
def mask_of_increments(v):
    return sum(1 << (r - 1) for r in accumulate(x for x in v if x))

splits = []
for T in ranks:
    gaps = tuple(b - a for a, b in zip((0,) + T, T))
    splits.append([(mask_of_increments(v),
                    mask_of_increments(tuple(b-a for a, b in zip(v, gaps))))
                   for v in product(*(range(d+1) for d in gaps))])

def mul(A, B):
    return tuple(sum(A[i]*B[j] for i, j in pairs) for pairs in splits)

# Theorem 4.9, with flag h obtained by subset inclusion-exclusion.
def gamma_weights(j, t):
    return sum((-1)**(6-j-t.bit_count()) for s in range(32)
               if s.bit_count() == j and not (s & (s << 1)) and not (s & t))
weights = [[(t, v) for t in range(64) if (v := gamma_weights(j, t))]
           for j in range(4)]
def gamma(A):
    return tuple(sum(v*A[t] for t, v in row) for row in weights)

def uniform(d, n):
    def flag(T):
        a, w = 0, 1
        for b in T:
            if b > d:
                return 0
            if b < d:
                w *= comb(n-a, b-a)
            a = b
        return w
    return tuple(map(flag, ranks))

def rank3(points, lines, incidences):
    return tuple((1, points, lines, incidences)[s & 3] if s < 8 else 0
                 for s in range(64))

assert gamma(uniform(7, 7)) == (1, 114, 720, 272)

def disc(g):
    a, b, c, d = g  # ascending order
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def newton(A):
    A = A.copy()
    for axis in range(A.ndim):
        B = np.moveaxis(A, axis, 0)
        W = B.copy()
        for i in range(len(B)):
            B[i] = W[0]
            W = np.diff(W, axis=0)
    return A

def summarize(name, D, base):
    C = newton(D)
    signs = Counter((c > 0) - (c < 0) for c in C.flat)
    print(name, "base gamma:", base, "base discriminant:", disc(base))
    print("discriminant grid shape:", D.shape, "min:", min(D.flat))
    print("Newton coefficient signs:", dict(signs),
          "min positive:", min(c for c in C.flat if c > 0))
    for ix in np.ndindex(C.shape):
        if C[ix] < 0:
            print("first negative Newton coefficient:", ix, C[ix])
            break

# Gamma has separate degree at most (6,2) in (q,n): each plane
# contributes at most degree 3 in q and the third block at most 2 in n.
# Hence a (25,9) grid determines the entire quartic discriminant.
D = np.empty((25, 9), dtype=object)
for i, q in enumerate(range(2, 27)):
    p = q*q + q + 1
    pg = rank3(p, p, (q+1)*p)
    pair = mul(pg, pg)
    for j, n in enumerate(range(3, 12)):
        g = gamma(mul(pair, rank3(2*n, n*n+2, 2*n*n+2*n)))
        if i == j == 0:
            base = g
        D[i,j] = disc(g)
        if D[i,j] <= 0:
            print("plane nonpositive discriminant (check prime power):", q, n, g, D[i,j])
summarize("planes and lines", D, base)

# Each flag has final rank <= 6. Thus gamma has degree <= 6 separately
# in k,m,n, and the discriminant has degree <= 24 in each.
ks, ms, ns = range(4, 29), range(5, 30), range(3, 28)
D = np.empty((25, 25, 25), dtype=object)
unit = (1,) + (0,)*63
choose = [[comb(k, h) for h in range(7)] for k in ks]
pairs = [mul(uniform(4,m), uniform(4,m)) for m in ms]
first_bad = None
for z, n in enumerate(ns):
    L = uniform(2, n)
    active = (0,) + L[1:]
    powers = [unit]
    for h in range(6):
        powers.append(mul(powers[-1], active))
    for y, pair in enumerate(pairs):
        rows = list(zip(*(gamma(mul(pair, P)) for P in powers)))
        for x, k in enumerate(ks):
            g = tuple(sum(a*b for a,b in zip(row, choose[x])) for row in rows)
            if x == y == z == 0:
                base = g
            D[x,y,z] = disc(g)
            if D[x,y,z] <= 0 and first_bad is None:
                first_bad = (k, ms[y], n, g, D[x,y,z])
print("uniform-block first nonpositive grid discriminant:", first_bad)
summarize("uniform blocks", D, base)
```
