```python
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb

def f(m):
    return max(0, 5-m) + 3*max(0, 3-m)

raw = tuple(f(min(s, 12-s)) for s in range(13))
clipped = tuple(min(6, x) for x in raw)

# If the cut points A -> B, bound indegrees on A and outdegrees on B.
# Given their sum <= E, discrete convexity of the *unclipped* f gives
# a lower bound by balancing the degrees as evenly as possible.
def side_bound(x, deleted):
    n, t = sum(x), sum(deleted)
    E = (comb(n, 2) - sum(comb(i, 2) for i in x)
         + n*t - sum(i*j for i, j in zip(x, deleted)))
    d, rem = divmod(E, n)
    return (n-rem)*f(d) + rem*f(d+1)

cuts = {}
for deleted in product(range(3), repeat=5):
    t = sum(deleted)
    if t > 2:
        continue
    for A in product(*(range(4-j) for j in deleted)):
        a = sum(A)
        if not 1 <= a <= (15-t)//2:
            continue
        B = tuple(3-i-j for i, j in zip(A, deleted))
        cost = side_bound(A, deleted) + side_bound(B, deleted)
        cuts[t, a] = min(cuts.get((t, a), cost), cost)
print("Cut lower bounds on raw W3, in increasing smaller-side size:")
for t in range(3):
    print("deletions", t, [cuts[t, a] for a in range(1, (15-t)//2+1)])
assert min(cuts.values()) >= 6
# Clipping each vertex at 6 leaves the event W3 < 6 unchanged.

def mul(p, q):
    out = [0]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i+j] += x*y
    return out

def profiles(r):
    for a in range(r+1):
        for b in range(a, r+1):
            for c in range(b, r+1):
                d = 2*r-a-b-c
                if c <= d <= r:
                    yield a, b, c, d

def enumerate_r(r):
    q = comb(r, 3)
    factors = [tuple(comb(a, j)*comb(r-a, 3-j) for j in range(4))
               for a in range(r+1)]
    pairs = {(a,b): mul(factors[a], factors[b])
             for a in range(r+1) for b in range(a, r+1)}
    if r == 7:
        # Independent check using actual triples of labeled vertices,
        # with labels 0,...,a-1 designated as outneighbors.
        triples = list(combinations(range(r), 3))
        hits = [[sum(x < a for x in T) for T in triples] for a in range(r+1)]
        h2 = {(a,b): Counter(x+y for x in hits[a] for y in hits[b])
              for a,b in pairs}
    rows = []
    for a,b,c,d in profiles(r):
        p = mul(pairs[a,b], pairs[c,d])
        assert sum(p) == q**4
        if r == 7:
            direct = [0]*13
            for i, n in h2[a,b].items():
                for j, m in h2[c,d].items():
                    direct[i+j] += n*m
            assert direct == p
        rows.append(((a,b,c,d), sum(x*y for x,y in zip(p,raw)),
                     sum(x*y for x,y in zip(p,clipped))))
    for idx, label in ((1,"raw"), (2,"clipped")) if r == 7 else ((2,"clipped"),):
        N = max(row[idx] for row in rows)
        winners = [row[0] for row in rows if row[idx] == N]
        EW = Fraction(15*N, q**4)
        # q^5 sets times (1-EW/6): the subtracted term is 5*q*N/2,
        # not 5*N/2, since N has denominator q^4 rather than q^5.
        count = max(0, q**5 - (5*q*N)//2)
        print(f"r={r} {label}: profiles={len(rows)} Nmax={N} "
              f"maximizers={winners} E_bound={EW} "
              f"below_6={EW < 6} certified_sets={count}/{q**5}")

for r in range(7, 33):
    enumerate_r(r)
```
