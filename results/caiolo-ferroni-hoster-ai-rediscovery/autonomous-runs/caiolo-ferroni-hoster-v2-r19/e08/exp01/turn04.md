```python
from functools import cache
from itertools import combinations
from math import comb, factorial
from collections import Counter
import sympy as sp

N = 32
bits = N + factorial(N).bit_length() + 2
X = 1 << bits
B = [[comb(i,j) for j in range(i+1)] for i in range(N+1)]

def solve_Q(r, buckets):
    if not r:
        return 1
    v = (-1)**r * ((X-1) << (bits*r))
    for j,w in enumerate(buckets):
        if w:
            assert 0 < j <= r
            v += (-1)**(j+1) * ((w << (bits*(j+1))) - w)
    h,rem = divmod(v,X-1)
    assert rem == 0
    return h

def unpack(h,r):
    D = max(r-1,0)
    p = [(h >> (bits*i)) & (X-1) for i in range(D+1)]
    assert h >> (bits*(D+1)) == 0 and p == p[::-1]
    g = []
    for i in range(D//2+1):
        g.append(p[i])
        for j,c in enumerate(B[D-2*i]):
            p[i+j] -= g[-1]*c
    assert not any(p)
    return tuple(g)

def rk(a,b):
    return min(3,min(2,a)+b)

@cache
def cyclic(a,b):
    return (not a or rk(a-1,b)==rk(a,b)) and (not b or rk(a,b-1)==rk(a,b))

@cache
def orbit(a,b):
    r = a+b-rk(a,b)
    if a and rk(a-1,b)<rk(a,b):
        return orbit(a-1,b)
    if b and rk(a,b-1)<rk(a,b):
        return orbit(a,b-1)
    w = [0]*(r+1)
    for u in range(a+1):
        for v in range(b+1):
            if (u,v)!=(a,b) and cyclic(u,v):
                w[r-u-v+rk(u,v)] += B[a][u]*B[b][v]*orbit(u,v)
    return solve_Q(r,w)

@cache
def g1(n,l):
    return unpack(orbit(l,n-l),n-3)

def histogram_gamma(n,hist):
    U = g1(n,0)
    return tuple(u+sum(h*(g1(n,l)[i]-u) for l,h in hist.items())
                 for i,u in enumerate(U))

z = sp.Symbol("z")
def counts(g):
    f = sp.Poly.from_list(list(reversed(g)),z,domain=sp.ZZ).sqf_part()
    return f.degree(),int(f.count_roots(-sp.oo,0)),int(f.count_roots(0,sp.oo))

# Independent calculation: determinant tests on a labeled point set, then
# solve on the actual flat lattice, without assuming additivity by line size.
def direct(q,P):
    n = len(P)
    E = (1<<n)-1
    sec = {}
    for i,j in combinations(range(n),2):
        a,b,c = P[i]
        u,v,w = P[j]
        normal = (b*w-c*v,c*u-a*w,a*v-b*u)
        assert any(t%q for t in normal)
        sec[i,j] = sum(1<<k for k,p in enumerate(P)
                       if sum(t*y for t,y in zip(normal,p))%q==0)
    hist = Counter(s.bit_count() for s in set(sec.values()) if s.bit_count()>=3)
    ranks = [0]*(E+1)
    h = [0]*(E+1)
    h[0] = 1
    fc = Counter({n-3:1})
    for s in range(1,E+1):
        i = (s&-s).bit_length()-1
        t = s ^ (1<<i)
        if not t:
            ranks[s] = 1
        else:
            j = (t&-t).bit_length()-1
            ranks[s] = 2 if not s & ~sec[i,j] else 3
        t = s
        while t and ranks[s^(t&-t)] == ranks[s]:
            t ^= t&-t
        if t:
            continue
        r = s.bit_count()-ranks[s]
        w = [0]*(r+1)
        w[r] = 1
        u = (s-1)&s
        while u:
            if h[u]:
                w[r-u.bit_count()+ranks[u]] += h[u]
            u = (u-1)&s
        h[s] = solve_Q(r,w)
        fc[n-3-r] += 1
    assert ranks[E]==3 and h[E]
    g = unpack(h[E],n-3)
    assert g == histogram_gamma(n,hist)
    return dict(sorted(hist.items())),tuple(fc[i] for i in range(n-2)),g,counts(g)

def plane(q):
    return [(x,y,1) for x in range(q) for y in range(q)] + \
           [(1,y,0) for y in range(q)] + [(0,1,0)]

for name,q,P in (
    ("PG(2,3)",3,plane(3)),
    ("PG(2,3) minus (0,1,0)",3,plane(3)[:-1]),
    ("two long lines and two affine outliers",5,
     [(1,y,0) for y in range(5)]+[(0,1,0)]+
     [(x,0,1) for x in range(4)]+[(0,1,1),(1,3,1)])
):
    print(name, "long-line counts, dual flat counts by rank, gamma, "
          "(sqf degree, negative, positive roots):",direct(q,P),flush=True)

# Diagnose the first coarse-simplex failures separately from any matroid.
for n,l in ((7,5),(14,12),(15,12),(16,13),(21,17),(27,22),(31,26)):
    U,V = g1(n,0),g1(n,l)
    s,b = comb(l,2),comb(n,2)
    W = tuple(s*u+b*(v-u) for u,v in zip(U,V))
    assert W[0]==s*comb(n-1,3)-b*comb(l,3)
    print("virtual n,l",n,l,"cleared constant",W[0],
          "root counts",counts(W),"coefficients" if n==15 else "",W if n==15 else "",
          flush=True)

# With three outside points, either they span a line (possibly meeting
# the large line), or up to three of their pairs lie on distinct triples.
for n in (15,21,31):
    l = n-3
    hs = [{l:1,3:k} for k in range(4)]+[{l:1,4:1}]
    gg = [histogram_gamma(n,h) for h in hs]
    print("actual n,l",n,l,"all five histograms; distinct root-count triples",
          sorted(set(map(counts,gg))),"constant range",min(g[0] for g in gg),
          max(g[0] for g in gg),flush=True)
```
