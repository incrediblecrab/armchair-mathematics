```python
from itertools import product, permutations, accumulate
from functools import cache
from fractions import Fraction
from math import comb
from collections import Counter
import numpy as np

mu = (4, 4, 3, 2, 1)
n = sum(mu)
h = tuple(sum(r > j for r in mu) for j in range(mu[0]))
D = sum(comb(r, 2) for r in mu)
B = sum(i*r for i, r in enumerate(mu, 1))

# Columns are stored bottom first. For each triple, the reading-order
# tie break is u,v,w. The cycle u->v->w is clockwise, so odd parity
# of the three strict comparisons means counterclockwise.
@cache
def columns(L, height, maj):
    def major(c):
        return sum(height-i for i in range(1, height) if c[i] > c[i-1])
    return tuple(c for c in product(range(L), repeat=height) if major(c) == maj)

def layer(L, J):
    H = np.zeros((15**(L-1), D+1), dtype=np.int64)
    for js in product(range(J+1), repeat=len(h)):
        if sum(js) != J:
            continue
        cs = [columns(L, height, j) for height, j in zip(h, js)]
        shape = tuple(map(len, cs))
        ix = np.ix_(*(np.arange(s) for s in shape))
        weight = np.zeros(shape, dtype=np.int64)
        inv = np.zeros_like(weight)
        for i, ci in enumerate(cs):
            codes = [sum(c.count(a)*15**a for a in range(L-1)) for c in ci]
            weight += np.array(codes)[ix[i]]
            for j in range(i+1, len(cs)):
                def pair(c, e):
                    total = 0
                    for r, v in enumerate(e):
                        u, w = c[r], c[r-1] if r else L
                        total += ((u > v) + (u > w) + (v > w)) % 2
                    return total
                P = np.array([[pair(c, e) for e in cs[j]] for c in ci])
                inv += P[ix[i], ix[j]]
        assert inv.min() >= 0 and inv.max() <= D
        H += np.bincount((weight*(D+1)+inv).ravel(), minlength=H.size).reshape(H.shape)
    return H

M = {0: layer(4, 0), 1: layer(3, 1)}

def parts(n, cap):
    if n == 0:
        yield ()
    for a in range(min(n, cap), 0, -1):
        for rest in parts(n-a, a):
            yield (a,)+rest

def transpose(a):
    return tuple(sum(r > j for r in a) for j in range(a[0]))

def encode(w):
    return sum(a*15**i for i, a in enumerate(w[:-1]))

for J, L in [(0, 4), (1, 3)]:
    for a in parts(n, n):
        if len(a) <= L:
            w = a+(0,)*(L-len(a))
            assert all(np.array_equal(M[J][encode(w)], M[J][encode(v)])
                       for v in set(permutations(w)))

@cache
def schur(J, a):
    L = 4-J
    assert len(a) <= L
    a = a+(0,)*(L-len(a))
    delta = tuple(reversed(range(L)))
    s = np.zeros(D+1, dtype=np.int64)
    for p in permutations(range(L)):
        w = tuple(a[i]+delta[i]-delta[p[i]] for i in range(L))
        if min(w) >= 0:
            parity = sum(p[i] > p[j] for i in range(L) for j in range(i+1, L))
            s += (-1)**parity * M[J][encode(w)]
    assert min(s) >= 0
    return tuple(map(int, s))

def down(a):
    for i, r in enumerate(a):
        if i+1 == len(a) or r > a[i+1]:
            yield tuple(x for x in a[:i]+(r-1,)+a[i+1:] if x)

def up(a):
    for i in range(len(a)+1):
        if i == len(a):
            yield a+(1,)
        elif i == 0 or a[i-1] > a[i]:
            yield a[:i]+(a[i]+1,)+a[i+1:]

targets = [a for a in parts(n, 3) if a[0] == 3 and
           all(x <= y for x, y in zip(accumulate(a+(0,)*n), accumulate(mu+(0,)*n)))]
assert schur(0, h) == (0,)*D+(1,)
data = {}
for lam in targets:
    a = transpose(lam)
    N = Counter(tau for pred in down(a) for tau in up(pred))
    assert N[a] == len(list(down(a)))
    A, E = schur(0, a), schur(1, a)
    R = tuple(sum(c*schur(0, tau)[i] for tau, c in N.items()) for i in range(D+1))
    data[lam] = (A, E, R, tuple(e-r for e, r in zip(E, R)))

def conv(poly, d):
    return sum(v*comb(d-i+13, 13) for i, v in enumerate(poly) if i <= d)

print("mu, columns, B, D, width-three targets:", mu, h, B, D, len(targets))
print("filling totals (maj=0 on four letters; maj=1 on three):",
      int(M[0].sum()), int(M[1].sum()))
print("m | negative zero positive | smallest positive | maximum | negative numerator entries in band")
allvals, neg, cancellations = [], [], []
for m in range(2, 13):
    vals, rawneg = [], 0
    for lam, (A, E, R, C) in data.items():
        for d in range(m, 2*m):
            base, corr = conv(A, d), conv(C, d-m)
            val = base+corr
            vals.append(val)
            rawneg += ((A[d] if d <= D else 0)+C[d-m] < 0)
            if val < 0:
                neg.append((val, m, d, lam, base, corr))
            if base and corr < 0:
                cancellations.append((Fraction(val, base), m, d, lam, base, corr))
    allvals.extend(vals)
    print(m, sum(v < 0 for v in vals), vals.count(0), sum(v > 0 for v in vals),
          min((v for v in vals if v > 0), default=None), max(vals), rawneg)
print("total, negative, zero, positive:", len(allvals), len(neg),
      allvals.count(0), sum(v > 0 for v in allvals))
if neg or cancellations:
    record = min(neg) if neg else min(cancellations)
    _, m, d, lam, base, corr = record
    print("negative witness" if neg else "largest fractional reduction from base",
          "lambda,m,d,base,correction,result:", lam, m, d, base, corr, base+corr)
    print("G0, G1, p1*dG0/dp1, G1-p1*dG0/dp1 (ascending q-degree):", data[lam])
```
