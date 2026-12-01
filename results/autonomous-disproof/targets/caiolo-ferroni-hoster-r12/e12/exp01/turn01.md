```python
from functools import cache
from fractions import Fraction
from collections import Counter
from sympy import factorint

@cache
def gaussian(q, n, k):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gaussian(q, n-1, k-1) + q**k * gaussian(q, n-1, k)

def solve(R, terms, source=True):
    # Top-column back-substitution in A H* = Z, or its homogeneous variation.
    p = [0]*(R+1)
    if source:
        p[R] = (-1)**R
    for gap, multiplicity, h in terms:
        a = -((-1)**gap)*multiplicity
        for i, v in enumerate(h):
            if v:
                av = a*v
                for j in range(gap+1):
                    p[i+j] += av
    return tuple(p)

@cache
def pg(q, r):
    # Top column for a vector-space lattice of rank r.
    return solve(r, ((j, gaussian(q, r, j), pg(q, r-j))
                     for j in range(1, r+1)))

def full(q, s):
    h = {}
    for n in range(5, -1, -1):
        # Infinity flat of vector dimension n, including the bottom n=0.
        terms = [(e-n, gaussian(s, 5-n, e-n), h[e])
                 for e in range(n+1, 6)]
        terms += [(d+1-n, gaussian(q, 5-n, d-n)*q**(5-d), pg(q, 5-d))
                  for d in range(n, 6)]
        h[n] = solve(6-n, terms)
    if s == q:
        assert h[0] == pg(q, 6) and h[0][0] == q**15
    return h[0]

def slope(q, s, c, k):
    # u=q^c-N. Only infinity flats inside T=K intersect F_s^5 change;
    # k=dim_s T. Return the coefficient of u, not the value at u=1.
    v = {}
    for n in range(k, -1, -1):
        terms = [(e-n, gaussian(s, k-n, e-n), v[e])
                 for e in range(n+1, k+1)]
        terms += [(d+1-n, -gaussian(q, 5-c-n, d-n)*q**(5-c-d), pg(q, 5-d))
                  for d in range(n, 6-c)]
        v[n] = solve(6-n, terms, False)
    return v[0]

def gamma(h):
    assert h[6] == 0 and h[:6] == h[5::-1]
    a = h[0]
    b = h[1]-5*a
    return a, b, h[2]-10*a-3*b

def disc(g):
    a,b,c = g
    return b*b-4*a*c

def mixed(g,h):
    return g[1]*h[1]-2*(g[0]*h[2]+g[2]*h[0])

def plus(g,v,u):
    return tuple(a+u*b for a,b in zip(g,v))

def run():
    orders = [s for s in range(2,65) if len(factorint(s)) == 1]
    degrees = list(range(1,13)) + [16,24,32]
    grid = sorted((s**m,s,m) for s in orders for m in degrees)
    counts, argmins = Counter(), Counter()
    best_raw = None
    samples = []
    for q,s,m in grid:
        g = gamma(full(q,s))
        for c in range(1,6):
            L = (q-2)**c
            # The column span of pi over F_s has any dimension from
            # c to min(5,mc): start with an F_q-basis, then extend over F_s.
            for k in range(5-c, max(0,5-m*c)-1, -1):
                v = gamma(slope(q,s,c,k))
                end = plus(g,v,L)
                assert min(g+end) > 0
                A, B, C = disc(v), 2*mixed(g,v), disc(g)
                candidates = {0,L}
                if A > 0:
                    f = (-B)//(2*A)
                    candidates.update(i for i in (f,f+1) if 0 < i < L)
                D,u = min((A*i*i+B*i+C,i) for i in candidates)
                gu = plus(g,v,u)
                assert D == disc(gu)
                key = (s,m,c,k,q**c-u)
                counts["kernel types"] += 1
                counts["type,N tuples"] += L+1
                counts["nonpositive mixed Bernstein coefficient"] += mixed(g,end) <= 0
                argmins["singleton" if L == 0 else
                        "full" if u == 0 else "sparsest" if u == L else "interior"] += 1
                if best_raw is None or D < best_raw[0]:
                    best_raw = D,key,gu
                if D <= 0:
                    print("DISCRIMINANT HIT: (s,m,c,k,N), q, gamma, Delta, ascending H*")
                    a,b,z = gu
                    h = (a,5*a+b,10*a+3*b+z)
                    print(key,q,gu,D,h+h[::-1])
                    print("full gamma; slope per missing quotient vector:",g,v)
                    return
                if (s,m) == (2,2):
                    samples.append((c,k,q**c-u,D))
                if s == 2 and m in (3,6,12,24) and c in (1,5) and k == 0:
                    print("trend (m,c,k,N_at_minD), floor(10^8*q^2*D/g0^2):",
                          (m,c,k,q**c-u), (10**8*q*q*D)//gu[0]**2)
    print("s =",orders,"; m =",degrees)
    print("counts:",dict(counts),"; minimizers:",dict(argmins))
    print("smallest raw Delta, (s,m,c,k,N), gamma:", best_raw)
    print("s=2,m=2: (c,k,N_at_minD,minD):",samples)

run()
```
