```python
from itertools import product
from functools import lru_cache
from math import comb, prod
import numpy as np
import sympy as sp

def kernel_gamma(r, N):
    s, p, e = (4, 6, 8) if r == 8 else (3, 5, 6)
    caps = [0 if not J else s if J.bit_count() == 1 else
            (e if J == 12 else p) if J.bit_count() == 2 else r
            for J in range(16)]
    outside = [tuple(i for i in range(4) if not (J >> i & 1)) for J in range(16)]

    @lru_cache(None)
    def rank(a):
        return min(c + sum(a[i] for i in I) for c, I in zip(caps, outside))

    flats = sorted((rank(b), b) for b in product(*(tuple(range(s))+(n,) for n in N))
                   if all(rank(b[:i]+(v+1,)+b[i+1:]) > rank(b)
                          for i,v in enumerate(b) if v < N[i]))
    assert flats[0] == (0,(0,)*4) and flats[-1] == (r,N)

    # U=zeta^sgn, V=(zeta^rev)^sgn.  The twisted reversed kernel is V^{-1}U.
    # From the reduced-kernel definition, H* = T^{-1}V,
    # where T=(xV-U)/(x-1) has interval entries (-1)^d(1+x+...+x^d).
    F = []
    H = [0]*(r+1)
    for j,(h,b) in enumerate(flats):
        f = [int(h == 0)] + [0]*h
        for k in range(j):
            l,a = flats[k]
            if l >= h or any(v>w for v,w in zip(a,b)):
                continue
            d = h-l
            mult = (-1)**d * prod(comb(w,v) for v,w in zip(a,b))
            for i, t in enumerate(F[k]):
                z = mult*t
                for m in range(d+1):
                    f[i+m] -= z
                if h == r:
                    H[i+d] += z
        F.append(f)
    H = [a+b for a,b in zip(H,F[-1])]
    assert H.pop() == 0 and H == H[::-1]
    g = []
    for k in range(4):
        g.append(H[k] - sum(v*comb(r-1-2*i,k-i) for i,v in enumerate(g)))
    return tuple(g)

u = sp.symbols("u")
vals8 = [kernel_gamma(8,(n,n,4,4)) for n in range(5,12)]
P8 = [sp.Poly(sp.interpolate(list(enumerate(col)),u),u) for col in zip(*vals8)]
print("rank 8: coefficients of 12*gamma_j in powers of n-5, ascending")
A8 = []
for P in P8:
    Q = (12*P).set_domain(sp.ZZ)
    A8.append(np.array([int(Q.nth(i)) for i in range(7)],dtype=object))
    print(A8[-1].tolist())
print("rank 8 kernel-derived endpoint samples:", vals8[0], vals8[-1])

grid = np.empty((3,3,3,3,4),dtype=object)
for I in product(range(3),repeat=4):
    grid[I] = kernel_gamma(7,tuple(3+k for k in I))
print("rank 7 kernel-derived samples:", grid[0,0,0,0].tolist(),
      grid[1,1,2,2].tolist(),grid[0,2,1,2].tolist())
for axis in range(4):
    V = np.moveaxis(grid,axis,0)
    a,b,c = V.copy()
    V[0],V[1],V[2] = 2*a,4*b-3*a-c,a-2*b+c
A7 = [grid[...,i] for i in range(4)]
for r,A in [(8,A8),(7,A7)]:
    a,b,c,d = A
    print("rank",r,"coefficient signs for common separators (1/9,1/2);",
          "columns = constant, positive, zero, negative, smallest nonzero")
    for P in [a,-729*a+81*b-9*c+d,8*a-4*b+2*c-d,d]:
        v = list(P.flat)
        print(v[0],sum(t>0 for t in v), v.count(0),sum(t<0 for t in v),
              min(t for t in v if t))
```
