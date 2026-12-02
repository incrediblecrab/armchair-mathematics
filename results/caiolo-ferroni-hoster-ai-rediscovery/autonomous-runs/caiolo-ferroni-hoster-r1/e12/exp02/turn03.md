```python
from functools import cache
from fractions import Fraction
from math import comb, factorial
import sympy as sp

@cache
def gaussian(q,n,k):
    if not 0 <= k <= n:
        return 0
    if k in (0,n):
        return 1
    return gaussian(q,n-1,k-1) + q**k*gaussian(q,n-1,k)

def flag_gamma(q,k):
    # State (a,j,b,c) records the flats in A and B and the new labels.
    # A saturated patch has j=b=2 and contains all k labels.
    states = []
    for j in range(3):
        for a in range(j,6+j):
            for b in range(3):
                for c in range(min(k,3-j-b)+1):
                    states.append((a+b+c,(a,j,b,c)))
            if j == 2:
                states.append((a+2,(a,j,2,k)))
    states.sort(reverse=True)
    flags = {}
    for r,s in states:
        if r == 9:
            continue
        a,j,b,c = s
        counts = {0:1}
        for R,v in states:
            if R <= r:
                break
            if R == 9:
                continue
            A,J,B,C = v
            delta,eta = J-j,A-a-(J-j)
            if delta < 0 or eta < 0 or B < b or C < c:
                continue
            n = (q**((2-J)*eta) * gaussian(q,2-j,delta)
                 *gaussian(q,5-a+j,eta)*gaussian(q,2-b,B-b)*comb(k-c,C-c))
            bit = 1 << (R-1)
            for mask,f in flags[v].items():
                m = bit | mask
                counts[m] = counts.get(m,0) + n*f
        flags[s] = counts
    beta = [flags[0,0,0,0].get(m,0) for m in range(256)]
    for j in range(8):
        bit = 1 << j
        for m in range(256):
            if m & bit:
                beta[m] -= beta[m^bit]
    assert min(beta) >= 0
    g = [0]*5
    for m in range(128):
        if not (m & (m<<1)):
            g[m.bit_count()] += beta[255^m]
    return tuple(g)

def degree_lc(values):
    v = list(values)
    deg,lc = -1,0
    while v:
        deg += 1
        lc = Fraction(v[0],factorial(deg))
        v = [b-a for a,b in zip(v,v[1:])]
        if not any(v):
            return deg,lc

def slope(A,B):
    return Fraction(B[1]-A[1],B[0]-A[0])

t = sp.symbols("t")
for p in (1,2,3):
    D = 22+3*p
    samples = [flag_gamma(q,q**p) for q in range(4,4+D+3)]
    print("p",p,"independent Thm 4.9 gamma at q=4:",samples[0],flush=True)
    coeff = [degree_lc(v) for v in zip(*samples)]
    assert all(0 <= d <= D for d,c in coeff)
    print("leading q-terms (degree,coefficient):",coeff,flush=True)
    hull = []
    for i,(deg,lc) in enumerate(coeff):
        pt = (i,deg)
        while len(hull)>=2 and slope(hull[-2],hull[-1]) <= slope(hull[-1],pt):
            hull.pop()
        hull.append(pt)
    for L,R in zip(hull,hull[1:]):
        alpha = -slope(L,R)
        face = sp.Poly(sum(lc*t**(i-L[0]) for i,(deg,lc) in enumerate(coeff)
                           if deg+alpha*i == L[1]+alpha*L[0]),t,domain=sp.QQ)
        print("gamma root scale q^",alpha,"edge",L,R,
              "face polynomial in t/q^alpha:",sp.factor(face.as_expr()),
              "distinct negative face roots:",face.count_roots(-sp.oo,0),flush=True)
```
