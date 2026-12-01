```python
from functools import cache
from itertools import product
from math import comb, factorial, prod
from fractions import Fraction
from collections import Counter
import sympy as sp
from sympy.polys.rings import ring

def gaussian_table(n, z):
    rows = [[1]]
    for h in range(1, n + 1):
        p = rows[-1]
        rows.append([1] + [p[j-1] + z**j * p[j] for j in range(1, h)] + [1])
    return rows

def choose(n, k):
    if isinstance(n, int):
        return comb(n, k)
    if k == 0:
        return 1
    return prod(n-i for i in range(k)).quo_ground(sp.QQ(factorial(k)))

def compute(a, b, q, s):
    G = gaussian_table(a, q)
    J = gaussian_table(b, s)
    K = a+b-1
    C = [[choose(sum(s**e for e in range(d)), k) for k in range(K+1)]
         for d in range(b+1)]
    N = [[sum(J[j][d] * (-1)**(j-d) * s**comb(j-d, 2) * C[d][k]
              for d in range(j+1)) for k in range(K+1)] for j in range(b+1)]
    for h in range(b+1):
        assert all(sum(J[h][j]*N[j][k] for j in range(h+1)) == C[h][k]
                   for k in range(K+1))

    def recurse(r, lower):
        # Prop. 4.6: a proper lower flat of corank d contributes
        # (-1)^(d+1) n [d+1]_x F_lower. Prop. 4.7 cancels its last shift for H.
        F, H = [0]*(r+1), [0]*r
        for n, L in lower:
            if not n:
                continue
            d = r+1-len(L)
            assert d > 0
            m = n if d % 2 else -n
            for j, c in enumerate(L):
                w = m*c
                for e in range(j, j+d):
                    H[e] = H[e]+w
                F[j+d] = F[j+d]+w
        F = [c+(H[e] if e < r else 0) for e,c in enumerate(F)]
        assert F == F[::-1] and H == H[::-1]
        return F, H

    @cache
    def proper(i, k):
        if i+k == 0:
            return [1]
        return recurse(i+k, ((G[i][l]*comb(k,m), proper(l,m))
                             for l in range(i+1) for m in range(k+1)
                             if (l,m) != (i,k)))[0]

    full = []
    for h in range(b+1):
        lower = [(J[h][l], full[l]) for l in range(h)]
        for i in range(a):
            for k in range(h+a-i):
                count = G[a][i]*sum(J[h][j]*N[j][k]
                                     for j in range(max(0,k-a+i+1), min(h,k)+1))
                if count:
                    lower.append((count, proper(i,k)))
        F, H = recurse(a+h, lower)
        full.append(F)
    gamma = []
    for e in range(K//2+1):
        gamma.append(H[e]-sum(c*comb(K-2*j,e-j) for j,c in enumerate(gamma)))
    assert all(H[e] == sum(c*comb(K-2*j,e-j) for j,c in enumerate(gamma)
                           if j <= e <= K-j) for e in range(K+1))
    return H, gamma

t = sp.Symbol("t")
def variations(signs):
    a = [int(sp.sign(z)) for z in signs if z]
    return sum(x != y for x,y in zip(a,a[1:]))

def sturm(g):
    p = sp.Poly.from_list(g[::-1], gens=t, domain=sp.QQ)
    f = p.sqf_part()
    seq = f.sturm()
    return (p.degree(), f.degree(),
            variations([(-1)**h.degree()*h.LC() for h in seq]),
            variations([h.TC() for h in seq]),
            variations([h.LC() for h in seq]))

fields = (2,3,5,8,16,64)
grid = {}
for a,b in product((3,4,5), repeat=2):
    counts, ratios = Counter(), []
    for q,s in product(fields, repeat=2):
        H,g = compute(a,b,q,s)
        grid[a,b,q,s] = tuple(g)
        deg, sf, vm, v0, vp = sturm(g)
        counts[deg,sf,vm,v0,vp] += 1
        if sf != vm-v0 or g[0] <= 0:
            print("CANDIDATE a,b,q,s", (a,b,q,s), "H asc",H,"Gamma asc",g,
                  "Sturm", (deg,sf,vm,v0,vp), flush=True)
        for i in range(1,len(g)-1):
            ratios.append((Fraction(4*g[i-1]*g[i+1],g[i]**2), q,s,i))
    z,q,s,i = max(ratios)
    print("ranks",a,b,"Sturm (deg,sqf,Vminus,Vzero,Vplus)",dict(counts),
          "max 4*gprev*gnext/g^2",float(z),"at q,s,i",q,s,i,flush=True)
    if (a,b) == (3,3):
        print("quadratic best exact",z,"Gamma",grid[a,b,q,s],
              "reversed",grid[a,b,s,q], flush=True)

print("distinct Gamma under reversal, unordered distinct factors:",
      sum(g != grid[b,a,s,q] for (a,b,q,s),g in grid.items() if (a,q)<(b,s)),
      "of",comb(18,2),flush=True)

R,u,v = ring("u,v",sp.QQ)
def coeffstats(p):
    p = R(p)
    return (max(i for i,j in p),max(j for i,j in p),len(p),
            sum(c<0 for c in p.values()),str(p.get((0,0),0)))

for a,b in product((3,4,5),repeat=2):
    H,g = compute(a,b,2+u,2+v)
    for q,s in product(fields,repeat=2):
        assert tuple(sum(c*(q-2)**i*(s-2)**j for (i,j),c in p.items())
                     for p in g) == grid[a,b,q,s]
    minors = [g[i]**2-4*g[i-1]*g[i+1] for i in range(1,len(g)-1)]
    print("shifted a,b",a,b,"stats (deg_u,deg_v,#terms,#negative,constant)",
          "Gamma",list(map(coeffstats,g)),"Kurtz minors",list(map(coeffstats,minors)),
          flush=True)
```
