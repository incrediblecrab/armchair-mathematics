```python
from functools import cache
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import comb, factorial
import numpy as np

P = (2, 3, 5, 8)
pairs = list(product(P, repeat=2))
degree = {(p, r): 116 + 2*p + 2*r for p, r in pairs}
T = max(degree.values()) + 1
values = {pr: [0] for pr in pairs}

@cache
def path(dx, dy):
    return comb(dx + dy, dx) if dx >= 0 and dy >= 0 else 0

# A row path takes its horizontal steps at heights entry+i. Rows 1..4
# start at (mu_i,i); the other rows start at (1,y), y>=5, just after
# their diagonal cell. Their distinct starting heights encode those cells.
fixed = [(1, 4), (2, 3), (3, 2), (4, 1)]  # reverse order for Pfaffian sign

@cache
def wedge(x, h, z, k):
    # Sum of 2x2 path determinants over free starts 5 <= y < y'.
    # Peel off y=5; the remaining term translates both heights down one.
    if min(h, k) < 5:
        return 0
    return (wedge(x, h-1, z, k-1)
            + path(x-1, h-5)*path(z, k-6)
            - path(z-1, k-5)*path(x, h-6))

def fixed_entries(x, h):
    return [path(x-u, h-v) for u, v in fixed]

# Deleting the forced last horizontal step of rows 1 and 2 gives
# endpoints (15,a+1),(14,b+2) when their column-16 entries are a,b.
tip_pair = np.array([[wedge(15, a+1, 14, b+2) for b in range(T)]
                     for a in range(T)], dtype=object)

def pinned_core(t):
    ends = [(17-i, t+i-1) for i in range(3, 13)]
    n = len(fixed) + len(ends)
    B = [[0]*n for _ in range(n)]
    for j, (x, h) in enumerate(ends, 4):
        for i, v in enumerate(fixed_entries(x, h)):
            B[i][j], B[j][i] = v, -v
        for i, (z, k) in enumerate(ends[:j-4], 4):
            v = wedge(z, k, x, h)
            B[i][j], B[j][i] = v, -v

    @cache
    def pf(mask):
        if not mask:
            return 1
        bit = mask & -mask
        i = bit.bit_length()-1
        rest = todo = mask ^ bit
        s, sign = 0, 1
        while todo:
            b = todo & -todo
            v = B[i][b.bit_length()-1]
            if v:
                s += sign*v*pf(rest ^ b)
            todo ^= b
            sign = -sign
        return s

    # Expand the path-counting Pfaffian along its two pinned endpoints.
    full = (1 << n)-1
    d = pf(full)
    adj = np.zeros((n, n), dtype=object)
    for i in range(n):
        for j in range(i+1, n):
            v = (-1)**(i+j)*pf(full ^ (1 << i) ^ (1 << j))
            adj[i, j], adj[j, i] = v, -v
    pf.cache_clear()

    def columns(x, i):
        return np.array([fixed_entries(x, h) +
                         [wedge(z, k, x, h) for z, k in ends]
                         for h in range(i, i+t)], dtype=object)

    D = np.triu(d*tip_pair[:t, :t] + (columns(15, 1) @ adj) @ columns(14, 2).T)
    assert (D >= 0).all()
    return D

def pair_prefix(A):
    return np.triu(A.cumsum(axis=0).cumsum(axis=1))

W = np.triu(np.ones((T, T), dtype=object))
bounds = {}
for r in range(1, max(P)+1):
    W = pair_prefix(W)
    if r in P:
        bounds[r] = W

# Independent direct count for small t, testing the whole reconstructed
# shape, without paths, Pfaffians, or pair transfer.
def direct(p, r, t):
    lam = [16+p+r-i for i in range(r)] + [16+p, 15+p] + list(range(14, 4, -1))
    mu = [v-2 for v in lam[:r]] + [4, 3, 2, 1] + [0]*8
    assert sum(lam)-sum(mu) == degree[p, r]
    prev = None
    for i, (l, u) in enumerate(zip(lam, mu), 1):
        left, right = i+u, i+l-1
        rows = np.array(list(combinations_with_replacement(range(t), l-u)), dtype=np.int16)
        if prev is None:
            counts = np.ones(len(rows), dtype=object)
        else:
            lo, hi = max(left, oldleft), min(right, oldright)
            ok = np.ones((len(rows), len(prev)), dtype=bool)
            for j in range(lo, hi+1):
                ok &= rows[:, j-left, None] >= prev[None, :, j-oldleft]
            counts = ok @ counts
        prev, oldleft, oldright = rows, left, right
    return sum(counts)

for t in range(1, T+1):
    D = pinned_core(t)
    for p in range(1, max(P)+1):
        if p in P:
            # D[a,b] is after p-1 columns. Sum over the final lower
            # entry d: d>=c and d>=b. Keep BOTH upper entries a,c.
            G = D.cumsum(axis=1)[:, ::-1].cumsum(axis=1)[:, ::-1]
            for r in P:
                if t <= degree[p, r]+1:
                    v = int((G*bounds[r][:t, :t]).sum())
                    if t in (2, 3):
                        assert v == direct(p, r, t), (p, r, t, v)
                    values[p, r].append(v)
        if p < max(P):
            D = pair_prefix(D)

for p, r in pairs:
    m = degree[p, r]
    row = values[p, r]
    c = []
    while row:
        c.append(row[0])
        row = [y-x for x, y in zip(row, row[1:])]
    assert len(c) == m+2 and c.pop() == 0
    assert c[0] == 0 and c[1] == 1 and min(c[1:]) > 0
    linear = sum((Fraction((-1)**(k-1)*c[k], k) for k in range(1, m+1)), Fraction())

    # Convert the same Newton coefficients to all ordinary coefficients,
    # scaled by m!, by nested multiplication using the factors (t-k).
    scale = factorial(m)
    coeff = [c[m]]
    for k in range(m-1, -1, -1):
        coeff = ([scale//factorial(k)*c[k] - k*coeff[0]]
                 + [a-k*b for a, b in zip(coeff, coeff[1:])] + [coeff[-1]])
    assert coeff[0] == 0 and Fraction(coeff[1], scale) == linear
    neg = [j for j, v in enumerate(coeff) if v < 0]
    print((p, r), "m", m, "Omega(2)", values[p, r][2], "linear", linear,
          "positive", sum(v > 0 for v in coeff), "negative_degrees", neg, flush=True)
    if neg:
        print("certificate c =", c, flush=True)
```
