```python
from functools import cache, lru_cache
from itertools import product, combinations
from math import comb, prod
from fractions import Fraction
import numpy as np

seed = ((0,3),(3,6),(0,6),(0,2),(3,5),(6,8))
arcs = ((1,8),(2,4),(5,7),(2,5),(5,8),(2,8))  # first three mark 02,35,68
zero = (0,)*6

def crosses(ab, ij):
    a,b = ab
    i,j = ij
    return a<i<b<j or i<a<j<b

assert not any(crosses(a,b) for a,b in combinations(arcs,2))

@cache
def p(i,j):
    if i>j:
        return p(j,i)
    if j-i in (1,8):
        return {zero:1}
    if (i,j) in seed:
        return {tuple(int(s==(i,j)) for s in seed):1}
    a,b = next(s for s in seed if crosses(s,(i,j)))
    unit, = p(a,b)
    out = {}
    for P,Q in ((p(i,a),p(j,b)),(p(i,b),p(j,a))):
        for v,c in P.items():
            for w,t in Q.items():
                key = tuple(x+y-z for x,y,z in zip(v,w,unit))
                out[key] = out.get(key,0) + c*t
    return out

def C(x):
    return (x[1]-x[2], x[2]-x[0], x[0]-x[1])

def B(h):
    return tuple(x+y for x,y in zip(C(h[:3]),h[3:])) + tuple(-x for x in h[:3])

def invB(v):
    return tuple(-x for x in v[3:]) + tuple(x+y for x,y in zip(v[:3],C(v[3:])))

G, F = [], []
for arc in arcs:
    P = p(*arc)
    raw = {invB(v):n for v,n in P.items()}
    low = tuple(map(min,zip(*raw)))
    g = B(low)
    f = {tuple(x-y for x,y in zip(h,low)):n for h,n in raw.items()}
    assert f.get(zero)==1
    assert {tuple(x+y for x,y in zip(g,B(h))):n for h,n in f.items()} == P
    G.append(g)
    F.append(f)
    print("arc",arc,"g",g,"height terms",sorted(f.items()))

def part(f,outer):
    return {h[:3]:c for h,c in f.items() if h[3:]==outer}

z3 = (0,0,0)
units = [tuple(int(i==j) for i in range(3)) for j in range(3)]
AD = [(part(F[j],z3),part(F[j],units[j])) for j in range(3)]
fixed = [part(f,z3) for f in F[3:]]
assert all(len(a)+len(d)==len(f) and a and d for (a,d),f in zip(AD,F))
assert all(len(a)==len(f) for a,f in zip(fixed,F[3:]))

def times(P,terms):
    shape = tuple(s+max(t[j] for t in terms) for j,s in enumerate(P.shape))
    Q = np.zeros(shape,dtype=object)
    for t,c in terms.items():
        dest = tuple(slice(k,k+s) for k,s in zip(t,P.shape))
        Q[dest] += P if c==1 else c*P
    return Q

base = np.ones((1,1,1),dtype=object)
for terms,n in zip(fixed,(1,2,3)):
    for _ in range(n):
        base = times(base,terms)

def scan(m):
    powers = (m,m,m,1,2,3)
    g = tuple(sum(n*v[j] for n,v in zip(powers,G)) for j in range(6))
    shape = tuple(1+sum(n*max(h[j] for h in f) for n,f in zip(powers,F))
                  for j in range(3))

    @lru_cache(maxsize=16)
    def layer(u):
        P = base
        for (a,d),k in zip(AD,u):
            assert 0<=k<=m
            for _ in range(m-k):
                P = times(P,a)
            for _ in range(k):
                P = times(P,d)
        Q = np.zeros(shape,dtype=object)
        Q[tuple(slice(s) for s in P.shape)] = P*prod(comb(m,k) for k in u)
        return Q

    grid = sorted({1,m//2,m-1})
    for j in range(3):
        du = C(units[j])
        lo,md,hi = ([slice(None)]*3 for _ in range(3))
        lo[j],md[j],hi[j] = slice(None,-2),slice(1,-1),slice(2,None)
        best = None
        count = equal = failed = 0
        for u in product(grid,repeat=3):
            # B^{-1}e_{3+j}=(-e_j,C e_j), so the lower Laurent neighbor
            # has central height h+e_j and outer height u-C e_j.
            L = layer(tuple(x-y for x,y in zip(u,du)))[tuple(hi)]
            M = layer(u)[tuple(md)]
            R = layer(tuple(x+y for x,y in zip(u,du)))[tuple(lo)]
            indices = np.nonzero((L!=0) & (R!=0))
            count += len(indices[0])
            for ix in zip(*indices):
                l,b,r = L[ix],M[ix],R[ix]
                num,den = b*b,l*r
                failed += int(num<den)
                equal += int(num==den)
                if best is None or num*best[1]<best[0]*den:
                    h = tuple(int(k)+(i==j) for i,k in enumerate(ix)) + u
                    v = tuple(x+y for x,y in zip(g,B(h)))
                    best = (num,den,h,v,(l,b,r))
        assert best is not None
        num,den,h,v,triple = best
        print("m",m,"direction",seed[3+j],"layers",len(grid)**3,
              "positive_endpoint_pairs",count,"equal",equal,"failed",failed,
              "min_ratio",Fraction(num,den),"height",h,"Laurent_center",v,
              "LMR",triple,flush=True)
    layer.cache_clear()

for m in (3,6,9):
    scan(m)
```
