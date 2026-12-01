```python
from math import comb
from itertools import permutations
from functools import cache

@cache
def euler(j):
    a = [0] * max(1, j)
    for p in permutations(range(j)):
        a[sum(u > v for u, v in zip(p, p[1:]))] += 1
    return tuple(a)

def uniform(r, m, augmented=False):
    d = r - 1 + int(augmented)
    a = [comb(m-1, r-1)] + [0]*d
    for j in range(d):
        w = comb(m, j)*comb(m-j-1, r-j-1)
        for k, v in enumerate(euler(j)):
            for s in range(1, d-j+1):
                a[k+s] += w*v
    return a

def separator(a):
    d = len(a)-1
    g0 = a[0]
    g1 = a[1] - d*g0
    g2 = a[2] - comb(d,2)*g0 - (d-2)*g1
    return 4*g1 - 16*g0 - g2

def newton(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a,b in zip(values, values[1:])]
    return out

for r in (5,6):
    # Coefficientwise both sides have degree <= r-1 in m by Prop. 6.9.
    # Thus agreement at r distinct m proves Q(m) = -H*(U_{r,m}).
    fb = uniform(r-1,r-1,True)
    for m in range(r,2*r):
        f = uniform(r-1,m,True)
        H = uniform(r,m)
        assert all(u+v == comb(m,r-1)*w for u,v,w in zip(f,H,fb))
    cost = separator(uniform(r,r))
    # Disjoint (r-1)-shadows imply r*t <= C(n,r-1)-C(h,r-1).
    # Thus r*(-16G(-1/4)) >= W(n)-W(h).
    def W(m):
        return r*separator(uniform(r,m))-cost*comb(m,r-1)
    # W(m+1)-W(m) has degree <= r-2. Coefficients below are
    # in the basis C(m-r,j), all nonnegative when m >= r.
    coeff = newton([W(m+1)-W(m) for m in range(r,2*r-1)])
    print("rank",r,"Q identity verified; cost",cost,
          "Newton coefficients of W(m+1)-W(m):",coeff)
    print("strictly increasing for all m >= r:",coeff[0]>0 and min(coeff)>=0)
```
