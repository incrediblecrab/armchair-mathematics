```python
from fractions import Fraction as F
from itertools import permutations, product, combinations
from math import gcd, isqrt
from collections import defaultdict
from functools import reduce
import numpy as np
from scipy.optimize import linprog

# Physical tetrahedron has edge sqrt(2), so the target cost is 1/(2 sqrt(2)).
# Use Freudenthal simplices in cumulative barycentric coordinates a <= b <= c.
def mesh(n):
    cells = []
    for p in product(range(n), repeat=3):
        for perm in permutations(range(3)):
            v = list(p)
            vs = [tuple(v)]
            for j in perm:
                v[j] += 1
                vs.append(tuple(v))
            if all(a <= b <= c for a,b,c in vs):
                cells.append(tuple((n-b, n-a+b-c, c-a) for a,b,c in vs))
    assert len(cells) == n**3
    return cells

def hull(points):
    pts = sorted(set(points))
    def chain(it):
        h = []
        for p in it:
            while len(h) >= 2:
                a,b = h[-2:]
                if (b[0]-a[0])*(p[1]-a[1]) > (b[1]-a[1])*(p[0]-a[0]):
                    break
                h.pop()
            h.append(p)
        return h
    return chain(pts)[:-1] + chain(reversed(pts))[:-1]

# Rational polygon overlay. Each resulting area is tagged by the exact mask
# of cells that see it. Ignore polygon boundaries, which have zero area.
def overlay(cells, d):
    k = max(range(3), key=lambda j: abs(d[j]))
    i,j = (k+1)%3, (k+2)%3
    edges, xs = [], set()
    for cell in cells:
        h = hull((d[k]*p[i]-d[i]*p[k], d[k]*p[j]-d[j]*p[k]) for p in cell)
        es = []
        for a,b in zip(h, h[1:]+h[:1]):
            xs.add(F(a[0]))
            if a[0] == b[0]:
                continue
            if a[0] > b[0]:
                a,b = b,a
            m = F(b[1]-a[1], b[0]-a[0])
            es.append((a[0], b[0], m, a[1]-m*a[0]))
        edges.append(es)
    for (l,r,m,b),(L,R,M,B) in combinations(set(e for es in edges for e in es), 2):
        if m != M and max(l,L) < min(r,R):
            x = (B-b)/(m-M)
            if max(l,L) < x < min(r,R):
                xs.add(x)
    xs = sorted(xs)
    atom = defaultdict(F)
    for l,r in zip(xs,xs[1:]):
        x = (l+r)/2
        event = defaultdict(int)
        for t,es in enumerate(edges):
            for lo,hi,m,b in es:
                if lo < x < hi:
                    event[m*x+b] ^= 1 << t
        mask, last = 0, None
        for y,toggle in sorted(event.items()):
            if mask:
                atom[mask] += (y-last)*(r-l)
            mask ^= toggle
            last = y
        assert mask == 0
    return atom, abs(d[k])

n, scale = 2, 10**12
cells = mesh(n)
C, U = len(cells), (1 << len(cells))-1
dirs = [d for d in product(range(-3,4),repeat=3)
        if any(d) and next(x for x in d if x) > 0 and reduce(gcd,map(abs,d)) == 1]

# best[s] is a certified lower bound (scaled integer) for the least cost of
# assigning all cells of s to one net direction. Keep an actual witness too.
best, wit = [10**30]*(U+1), [None]*(U+1)
for d in dirs:
    atom,k = overlay(cells,d)
    z = [atom.get(s,F(0)) for s in range(U+1)]
    for j in range(C):
        for s in range(U+1):
            if s & (1<<j):
                z[s] += z[s^(1<<j)]
    D = sum(x*x for x in d)
    for s in range(1,U+1):
        q = (z[U]-z[U^s])/(k*n*n)
        # Exact relative cost = q * sqrt(8/D).
        low = isqrt((8*(q.numerator*scale)**2)//(D*q.denominator**2))
        if low < best[s]:
            best[s],wit[s] = low,(d,q,D)

dp, part = [0]+[10**30]*U, [0]*(U+1)
for s in range(1,U+1):
    t = s
    while t:
        if t & (s & -s) and best[t]+dp[s^t] < dp[s]:
            dp[s],part[s] = best[t]+dp[s^t],t
        t = (t-1)&s
print("cells, directions, certified optimum/target lower bound:", C,len(dirs),F(dp[U],scale))
s = U
while s:
    t = part[s]
    d,q,D = wit[t]
    print("witness cell mask, direction, relative cost q*sqrt(8/D):", t,d,q,D)
    s ^= t

# Test the stronger additive certificate: weights on individual cells that
# lower-bound every assignment, regardless of how its masks are partitioned.
A = np.array([[(s>>i)&1 for i in range(C)] for s in range(1,U+1)])
r = linprog(-np.ones(C), A_ub=A, b_ub=np.array(best[1:])/scale,
            bounds=(0,None),method="highs")
assert r.success
w = [F(float(x)).limit_denominator(10**6) for x in r.x]
print("candidate additive weights:",w,"sum:",sum(w))
print("certified against all masks using floored costs:",
      all(sum(w[i] for i in range(C) if s>>i&1)*scale <= best[s] for s in range(1,U+1)))
print("worst exact slack for uniform threshold weights (floored costs):",
      min(F(best[s],scale)-F(s.bit_count(),C) for s in range(1,U+1)))
```
