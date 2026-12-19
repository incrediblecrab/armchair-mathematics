```python
from collections import defaultdict
from functools import cache
from itertools import combinations
from fractions import Fraction
from math import comb, prod
import sympy as s

a,b,c,x,y,z = S = s.symbols("a b c x y z")
X,Y,Z = s.symbols("X Y Z")
seed = ((0,3),(3,6),(0,6),(0,2),(3,5),(6,8))
arcs = ((1,4),(1,7),(1,8),(4,7))
initial = dict(zip(seed,S))

def cross(u,v):
    i,j = u
    k,l = v
    return i < k < j < l or k < i < l < j

assert all(not cross(u,v) for family in (seed,arcs) for u,v in combinations(family,2))

@cache
def p(i,j):
    if i > j:
        return p(j,i)
    if j-i in (1,8):
        return s.S.One
    if (i,j) in initial:
        return initial[i,j]
    k,l = next(t for t in seed if cross((i,j),t))
    return s.cancel((p(i,k)*p(j,l) + p(i,l)*p(j,k))/initial[k,l])

def terms(f, variables):
    n,d = s.fraction(s.cancel(f))
    (de,unit), = s.Poly(d,*variables).terms()
    assert unit == 1
    return {tuple(i-j for i,j in zip(e,de)): int(v)
            for e,v in s.Poly(n,*variables,domain=s.ZZ).terms()}

# Test a Laurent change of variables on the exact Ptolemy expressions.
# If a disappears, fixing b,c,X,Y,Z isolates one scaled binomial in a.
factors, faces = [], []
for arc,shift in zip(arcs,(1,0,1,0)):
    f = p(*arc)
    factors.append(terms(f,S))
    g = s.cancel(a**shift * f.subs({x:(1+a)*X, y:a*Y, z:Z/a}))
    assert a not in g.free_symbols
    G = terms(g,(b,c,X,Y,Z))
    assert all(e[2] <= 0 and v > 0 for e,v in G.items())
    e = min(G, key=lambda e: e[2:]+e[:2])
    faces.append((e,G[e]))
    print(arc, "normalized factor:", g, "lowest (X,Y,Z then b,c) term:", e,G[e])

def multiply(f,g):
    out = defaultdict(int)
    for e,v in f.items():
        for h,w in g.items():
            out[tuple(i+j for i,j in zip(e,h))] += v*w
    return out

# Independent full Laurent expansions: check every 03-row, including endpoints.
F = factors[3]
for m in range(1,5):
    for f in factors[:3]:
        F = multiply(F,f)
    rows = defaultdict(dict)
    for (t,B,C,i,j,k),v in F.items():
        rows[B,C,i,j,k][t] = v
    for (B,C,i,j,k),row in rows.items():
        start,degree = k-j-2*m,-i
        assert degree >= 0 and len(row) == degree+1
        scale = row[start]
        assert all(row.get(start+r,0) == scale*comb(degree,r)
                   for r in range(degree+1))
    q = 3*m//2
    center = (q-2*m,-m,-1,-3*m,-m-1,-m-1)
    triple = tuple(F[(center[0]+r,)+center[1:]] for r in (-1,0,1))
    assert triple == tuple(comb(3*m,q+r) for r in (-1,0,1))
    print("full expansion:", m, "rows:", len(rows), "center:", center, "triple:", triple)

# Lexicographically lowest exponents add under products; their coefficients multiply.
for m in (3,4,10,31,1000,1001):
    powers = (m,m,m,1)
    B,C,i,j,k = (sum(w*e[t] for w,(e,v) in zip(powers,faces)) for t in range(5))
    scale = prod(v**w for w,(e,v) in zip(powers,faces))
    assert (B,C,i,j,k,scale) == (-m,-1,-3*m,-m-1,-m-1,1)
    q = 3*m//2
    L,M,R = (scale*comb(-i,q+r) for r in (-1,0,1))
    ratio = Fraction(M*M,L*R)
    assert ratio == Fraction((q+1)*(3*m-q+1),q*(3*m-q)) > 1
    print("m:", m, "exact ratio:", ratio, "triple:", (L,M,R) if m <= 10 else "omitted")
```
