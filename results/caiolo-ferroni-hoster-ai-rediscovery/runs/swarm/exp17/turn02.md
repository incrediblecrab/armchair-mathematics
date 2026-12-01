```python
from functools import cache
from math import comb
from sympy import ZZ
from sympy.polys.rings import ring

R, u, v = ring("u,v", ZZ)

@cache
def gb(d, j, Q):
    if not 0 <= j <= d:
        return R.zero
    if j == 0 or j == d:
        return R.one
    return gb(d-1,j,Q) + Q**(d-j)*gb(d-1,j-1,Q)

def sub(d,h,j,e,Q):
    if e > h:
        return R.zero
    if not h:
        return gb(d,j,Q)
    if e:
        return gb(d-1,j-1,Q)
    return Q**j * gb(d-1,j,Q)

def independent_gamma(n,k,b):
    Q,Y = 2+u,b+v
    states = sorted((a+c-h,a,c,h)
                    for h in (0,1)
                    for a in range(h,n+h)
                    for c in range(h,k+h)
                    if (a,c,h) != (1,1,1))
    top = states[-1]
    F = {}
    H = [R.zero for _ in range(top[0]+1)]
    for T in states:
        r,a,c,h = T
        if not r:
            F[T] = [R.one]
            continue
        ft = [R.zero for _ in range(r+1)]
        for (i,j,l,e),fs in F.items():
            d = r-i
            if d <= 0:
                continue
            w = sub(a,h,j,e,Q)*sub(c,h,l,e,Y)
            if not w:
                continue
            signed = (-1)**d * w
            for z,coef in enumerate(fs):
                val = signed*coef
                for shift in range(d+1):
                    ft[z+shift] -= val  # Proposition 4.6
                if T == top:
                    H[z+d] += val       # Proposition 4.7
        F[T] = ft
    for z,coef in enumerate(F[top]):
        H[z] += coef
    assert H.pop() == 0 and H == H[::-1]
    d = len(H)-1
    G = []
    for i in range(d//2+1):
        G.append(H[i] - sum((g*comb(d-2*j,i-j) for j,g in enumerate(G)),R.zero))
    assert G[0] == Q**comb(n,2)*Y**comb(k,2)-Q**comb(n-1,2)*Y**comb(k-1,2)
    return G

def stats(name,P):
    vals = [int(c) for c in P.values() if c]
    print(name, "bidegree", tuple(max(z[i] for z in P) for i in (0,1)),
          "terms",len(vals),"minimum",min(vals),"constant",P.get((0,0),0),
          "negative",sum(c<0 for c in vals))

for n,k,b in [(3,4,2),(6,2,4)]:
    G = independent_gamma(n,k,b)
    print("ranks",n,k,"corner gamma",[g.get((0,0),0) for g in G])
    if k==4:
        A,B,C = G
        stats("-4 G(-1/2)",2*B-4*A-C)
        D = B**2-4*A*C
    else:
        A,B,C,E = G
        Q = 2+u
        stats("-64 G(-1/4)",-64*A+16*B-4*C+E)
        stats("G(-q)",A-Q*B+Q**2*C-Q**3*E)
        D = B**2*C**2-4*A*C**3-4*E*B**3-27*A**2*E**2+18*A*B*C*E
    stats("discriminant",D)
```
