```python
from functools import cache
from itertools import product
from math import comb
from sympy import ZZ
from sympy.polys.rings import ring

R, u, v = ring("u,v", ZZ)
one, zero = R.one, R.zero

@cache
def gaussian(n, k, side):
    if k == 0 or k == n:
        return one
    z = (u, v)[side] + 2
    return gaussian(n-1, k-1, side) + z**k * gaussian(n-1, k, side)

def run(shape, expected):
    h,a,b,r = shape
    side = int(h != 2)
    q,s = u+2, (u,v)[side]+2
    top = (h,a,b)
    types = sorted((t for t in product(range(h+1),range(a+1),range(b+1))
                    if sum(t) < r), key=sum) + [top]

    # Z(t)_{LT}=t^d. The twisted reverse kernel is Z(-x)^(-1) Z(-1).
    # Thus H* = C^(-1) Z(-x), C=(x Z(-x)-Z(-1))/(x-1).
    # C_{LT}=(-1)^d(1+x+...+x^d). Compute the bottom row of C^(-1)
    # below the top. At the top the multiplication by Z(-x) cancels
    # the last term x^d of each inverse-recursion contribution.
    F = {}
    for t in types:
        e,i,j = t
        rank = r if t == top else sum(t)
        if rank == 0:
            F[t] = [one]
            continue
        row = [zero for _ in range(rank+1-int(t == top))]
        for (f,k,l), old in F.items():
            if f > e or k > i or l > j:
                continue
            d = rank-f-k-l
            n = (gaussian(e,f,0)*gaussian(i,k,0)*gaussian(j,l,side)
                 *q**((e-f)*k)*s**((e-f)*l))
            if d % 2 == 0:
                n = -n
            for m, z in enumerate(old):
                nz = n*z
                for p in range(m, m+d+1-int(t == top)):
                    row[p] = row[p] + nz
        F[t] = row
    H = F[top]
    assert H == H[::-1]
    g = []
    rem = H[:]
    for k in range(1+(r-1)//2):
        g.append(rem[k])
        for j in range(r-2*k):
            rem[k+j] = rem[k+j] - comb(r-1-2*k,j)*g[-1]
    assert not any(rem)
    assert tuple(int(p.get((0,0),0)) for p in g) == expected
    if len(g) == 3:
        A,B,C = g
        D = B**2-4*A*C
    else:
        A,B,C,E = g
        D = B**2*C**2-4*A*C**3-4*B**3*E-27*A**2*E**2+18*A*B*C*E
    def stats(p):
        return (max(i for i,j in p), max(j for i,j in p), len(p),
                sum(c<0 for c in p.values()), int(min(p.values())),
                int(p.get((0,0),0)))
    print("shape", shape, "gamma constant terms", expected,
          "D in ordinary powers of q-2,s-2: (deg1,deg2,nonzero,negative,min,const)",
          stats(D), flush=True)
    if side:
        assert all(D.get((j,i),0) == c for (i,j),c in D.items())
        if min(D.values()) < 0:
            # Since the sides are interchangeable, try the ordered wedge s>=q.
            W = {}
            for (i,j),c in D.items():
                for k in range(j+1):
                    m = (i+j-k,k)
                    W[m] = W.get(m,0) + c*comb(j,k)
            print("ordinary powers of q-2,s-q:",stats(R.from_dict(W)),flush=True)

for shape, expected in [
    ((0,4,4,6),(12096,188728,226169)),
    ((1,3,3,7),(4096,108304,289076,57213)),
    ((1,4,4,7),(1495040,35144208,83735228,14889241)),
    ((2,2,2,6),(2048,24712,25614)),
]:
    run(shape,expected)
```
