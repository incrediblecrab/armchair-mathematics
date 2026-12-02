```python
from functools import cache
from math import comb
from sympy import ZZ
from sympy.polys.rings import ring

A, u, x = ring("u,x", ZZ)
q = 2 + u

@cache
def gaussian(a, c):
    if c < 0 or c > a:
        return A.zero
    if c == 0:
        return A.one
    return gaussian(a-1, c-1) + q**c * gaussian(a-1, c)

def from_definitions(r, m):
    types = [(0, 0)] + sorted(
        ((a, b) for a in range(r-1) for b in (1, 2)),
        key=lambda t: (sum(t), t[1])
    )
    ranks = list(map(sum, types))
    n = len(types)
    Z = [[A.zero for j in types] for i in types]
    M = [[A.zero for j in types] for i in types]
    for j, (a, b) in enumerate(types):
        Z[0][j] = A.one
        for i in range(1, j+1):
            c, e = types[i]
            if c <= a and e <= b:
                Z[i][j] = gaussian(a, c) * q**((a-c)*e)
                if (b, e) == (2, 1):
                    Z[i][j] *= m
        M[j][j] = A.one
        for i in range(j):
            M[i][j] = -sum(M[i][k]*Z[k][j] for k in range(i, j))

    # Each matrix entry aggregates over lower flats of type i below one
    # fixed upper flat of type j. Matrix products therefore give convolution.
    H = [A.one]
    for j in range(1, n):
        h = A.zero
        for i in range(j):
            if not Z[i][j]:
                continue
            revchi = sum(M[i][k]*x**(ranks[k]-ranks[i])*Z[k][j]
                         for k in range(i, j+1))
            reduced = ((-1)**(ranks[j]-ranks[i]) * revchi).exquo(x-1)
            h += H[i] * reduced
        H.append(h)

    rem = H[-1]
    g = []
    for k in range((r-1)//2+1):
        p = sum((v*u**i for (i,j),v in rem.items() if j == k), A.zero)
        g.append(p)
        rem -= p*x**k*(1+x)**(r-1-2*k)
    assert not rem
    return g

def discriminant(g):
    a,b,c = g[:3]
    if len(g) == 3:
        return b*b-4*a*c
    d = g[3]
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

for r in (6, 7):
    L = from_definitions(r, 2)
    U = from_definitions(r, q+1)
    slope = [b-a for a,b in zip(L, from_definitions(r, 3))]
    assert U == [a+(q-1)*s for a,s in zip(L,slope)]
    print("rank",r,"gamma at q=m=2:",[p.get((0,0),0) for p in L])
    print("endpoint gamma minima over nonzero coefficients:",
          [[min(p.values()) for p in E] for E in (L,U)])
    # Reuse x as the mixing variable v after extracting gamma.
    D = discriminant([a+x*b for a,b in zip(L,U)])
    for j in range(2*(len(L)-2)+1):
        col = {i:int(c) for (i,k),c in D.items() if k == j}
        deg = max(col)
        print("v degree",j,"u degree",deg,"nonzero count",len(col),
              "minimum including gaps",min(col.get(i,0) for i in range(deg+1)),
              "constant",col.get(0,0))
```
