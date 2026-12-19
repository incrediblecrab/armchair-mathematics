```python
from itertools import combinations, product
from math import gcd
import numpy as np
import sympy as S

# Integer coordinates (u,v,q), q=2w. Lattice membership is q == v mod 2.
G = ((1,1,1), (1,-1,-1), (-1,-1,1), (-1,1,-1))  # 1,h,g,gh
chars = [(1,a,b,a*b) for a,b in product((1,-1), repeat=2)]
t, N, B, C = S.symbols("t n b c")
den = [S.Poly((1-t)*S.prod(1-s*t for s in elt), t) for elt in G]

def facets(n,b):
    V = ([(0,0,s*2*n) for s in (-1,1)] + [(s*b,0,0) for s in (-1,1)]
         + [(0,s,r) for s,r in product((-1,1), repeat=2)])
    assert all((q-v)%2 == 0 for u,v,q in V)
    F = set()
    for p,r,s in combinations(V,3):
        x,y,z = (i-j for i,j in zip(r,p))
        X,Y,Z = (i-j for i,j in zip(s,p))
        a = (y*Z-z*Y, z*X-x*Z, x*Y-y*X)
        scale = gcd(*a)
        if not scale:
            continue
        a = tuple(i//scale for i in a)
        dot = lambda v: sum(i*j for i,j in zip(a,v))
        d = dot(p)
        vals = [dot(v)-d for v in V]
        if min(vals) < 0 < max(vals):
            continue
        if max(vals) > 0:
            a,d = tuple(-i for i in a), -d
        assert d > 0  # origin is strictly interior
        F.add((*a,d))
    assert len(F) == 12
    for *a,d in F:
        assert sum(all(s*i == i for s,i in zip(e,a)) for e in G) == 1
    return F

def count(n,b,m,F):
    U,V,Q = np.ogrid[-m*b:m*b+1, -m:m+1, -2*m*n:2*m*n+1]
    closed = ((0*U + V-Q) % 2 == 0)
    interior = closed.copy() if m <= 2 else None
    for a,e,f,d in F:
        slack = m*d - a*U - e*V - f*Q
        closed &= slack >= 0
        if interior is not None:
            interior &= slack > 0
    fixed = (closed.sum(), closed[:,m,2*m*n].sum(),
             closed[m*b,m,:].sum(), closed[m*b,:,2*m*n].sum())
    return tuple(map(int,fixed)), None if interior is None else int(interior.sum())

# All-parameter calculation: at v=+-r, k=m-r, the closed layer has
# E(k) + r(2bk+1) points, E(k)=2nb*k^2+2c*k+1 (Pick's theorem).
E = 2*N*B*t*(1+t)/(1-t)**3 + 2*C*t/(1-t)**2 + 1/(1-t)
layers = (1+t)/(1-t)*E + 2*t/(1-t)**2*(2*B*t/(1-t)**2 + 1/(1-t))
axis = lambda k: 2*k*t/(1-t)**2 + 1/(1-t)
fixed_series = [layers, axis(B), axis(N), (1+t)*(1+t**2)/(1-t**2)**2]
phi = [S.Poly(S.cancel(d.as_expr()*f), t) for d,f in zip(den,fixed_series)]
trace2 = [p.nth(2) for p in phi]
mult2 = [S.expand(sum(s*x for s,x in zip(ch,trace2))/4) for ch in chars]
print("Symbolic traces, by degree (order 1,h,g,gh):")
for i in range(4):
    print(i, [p.nth(i) for p in phi])
print("Degree-2 multiplicities (++,+-,-+,--):", mult2)

params = sorted(set(product(range(1,11), repeat=2)) | {(29,1),(1,29),(21,14)})
zeros = 0
for n,b in params:
    c, F = gcd(n,b), facets(n,b)
    L, I = [(1,1,1,1)], []
    for m in range(1,6):
        fixed, inside = count(n,b,m,F)
        L.append(fixed)
        if m <= 2:
            I.append(inside)
    assert I == [2*n*b-2*c+1, 12*n*b+4*b-8*c+1]
    for i in range(6):
        row = tuple(int(sum(den[j].nth(k)*L[i-k][j] for k in range(min(i,4)+1)))
                    for j in range(4))
        predicted = tuple(int(p.nth(i).subs({N:n,B:b,C:c})) for p in phi)
        assert row == predicted, (n,b,i,row,predicted)
        sums = [sum(x*y for x,y in zip(ch,row)) for ch in chars]
        assert all(x >= 0 and x%4 == 0 for x in sums)
        if i == 2:
            mult = tuple(x//4 for x in sums)
            assert min(mult) == n*(b-1)
            zeros += min(mult) == 0
            if (n,b) in {(1,1),(29,1),(6,4)}:
                print((n,b), "I1,I2", I, "closed m=1,2", L[1:3],
                      "phi2", row, "multiplicities", mult)
print("Exact hull, stabilizer and lattice checks passed:", len(params),
      "pairs; degree-2 minimum zero for", zeros, "pairs.")
```
