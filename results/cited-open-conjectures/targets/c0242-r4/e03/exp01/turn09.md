```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb, prod
from time import monotonic
import sympy as sp

A, B = sp.symbols("A B")
start = monotonic()
stats = Counter()
hits, retained, positive_projections = [], [], []

@lru_cache(None)
def block(i, j):
    # Coefficients in ascending order of (X+i+1)...(X+j).
    f = [1]
    for k in range(i+1, j+1):
        f = [k*f[0], *(k*y+x for x,y in zip(f,f[1:])), f[-1]]
    return f

def equations(s):
    w = s[-1]
    h = [(-1)**x * prod(x-y for y in s if x!=y) for x in s]
    polys = []
    for i in range(4):
        a,b,c = s[i:i+3]
        u,v,t = (c-b)*h[i], (a-c)*h[i+1], (b-a)*h[i+2]
        coeff = Counter()
        for k,f in enumerate(block(a,c)):
            coeff[0,k] += u*f
        for l,f in enumerate(block(w-b,w-a)):
            for k,j in enumerate(block(b,c)):
                coeff[l,k] += v*f*j
        for l,f in enumerate(block(w-c,w-a)):
            coeff[l,0] += t*f
        e = sp.Poly.from_dict(dict(coeff), (B,A), domain=sp.ZZ).primitive()[1]
        assert e.degree(B)==c-a and e.degree(A)==c-a
        polys.append(e)
    return polys

def admissible_roots(f):
    return sorted(int(x) for x in f.ground_roots() if x.is_Integer and x>=0)

def test(s,g):
    E = equations(s)
    G = sp.Poly(0,A,domain=sp.ZZ)
    # Start with the two cheapest pairs; if a resultant is identically
    # zero it adds no constraint. It is never a certificate of exclusion.
    order = sorted(combinations(range(4),2),
                   key=lambda ij: E[ij[0]].degree()*E[ij[1]].degree())
    for i,j in order:
        R = E[i].resultant(E[j])
        stats["pair resultants"] += 1
        if R.is_zero:
            stats["zero pair resultants"] += 1
            continue
        G = G.gcd(R.primitive()[1])
        if G.degree()==0:
            stats["unit projection gcd"] += 1
            return
    if G.is_zero:
        h = E[0]
        for e in E[1:]:
            h = h.gcd(e)
        retained.append((g,"all six resultants zero",sp.factor(h.as_expr())))
        return
    stats["nonconstant projection gcd"] += 1
    aa = admissible_roots(G)
    if aa:
        positive_projections.append((g,aa))
    for a in aa:
        H = sp.Poly(0,B,domain=sp.ZZ)
        for e in E:
            H = H.gcd(e.eval(A,a))
        if H.is_zero:
            retained.append((g,"vertical component",a))
            continue
        for b in admissible_roots(H):
            n = a+b+s[-1]
            K = tuple(a+x for x in s)
            M = tuple(sum((-1)**k*comb(n,k)*(2*k-n)**j for k in K) for j in range(4))
            assert M==(0,0,0,0)
            hits.append((n,K,M))

for w in range(5,25):
    for inner in combinations(range(1,w),4):
        s = (0,*inner,w)
        g = tuple(b-a for a,b in zip(s,s[1:]))
        if g>g[::-1] or sum(x%2==0 for x in g)>1:
            continue
        test(s,g)
        stats["patterns"] += 1
        if monotonic()-start>215:
            break
    else:
        print("completed span",w,"cumulative patterns",stats["patterns"],
              "seconds",round(monotonic()-start,1),flush=True)
        continue
    print("partial span",w,"last completed gap pattern",g,flush=True)
    break
print("exact characteristic-zero elimination:",dict(stats))
print("patterns with any nonnegative integer in the projection:",len(positive_projections),
      positive_projections[:25])
print("shared components not settled by projection:",retained)
print("direct moment hits:",hits)
```
