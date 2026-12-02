```python
from functools import cache
from itertools import product
from math import comb
from collections import defaultdict
from sympy import ZZ, Poly, symbols
from sympy.polys.rings import ring

R, q, s = ring("q,s", ZZ)
t = symbols("t")

@cache
def gaussian(n, k, field):
    if k < 0 or k > n:
        return R.zero
    if k == 0 or k == n:
        return R.one
    x = q if field == "q" else s
    return gaussian(n-1, k-1, field) + x**k * gaussian(n-1, k, field)

def at22(p):
    return int(sum(c * 2**(i+j) for (i,j), c in p.items()))

def compute(d, a, b, r, delete):
    top = (d, a-d, b-d)
    types = sorted((p for p in product(*(range(n+1) for n in top))
                    if sum(p) < r and not (delete and p == (1,0,0))),
                   key=lambda p: (sum(p), p)) + [top]
    rank = [sum(p) for p in types[:-1]] + [r]
    field = "s" if d == 1 else "q"
    y = s if d == 1 else q
    flags, Z = [], []
    for i, (W,U,V) in enumerate(types):
        f = {0: R.one}
        row = [0]*(i+1)
        for j, (w,u,v) in enumerate(types[:i+1]):
            if w > W or u > U or v > V:
                continue
            n = (gaussian(W,w,"q") * gaussian(U,u,"q") * gaussian(V,v,field)
                 * q**((W-w)*u) * y**((W-w)*v))
            row[j] = at22(n)
            if 0 < j < i:
                bit = 1 << (rank[j]-1)
                for m, val in flags[j].items():
                    f[m|bit] = f.get(m|bit, R.zero) + n*val
        flags.append(f)
        Z.append(row)

    full = (1 << (r-1)) - 1
    beta = [flags[-1].get(m, R.zero) for m in range(full+1)]
    for i in range(r-1):
        bit = 1 << i
        for m in range(full+1):
            if m & bit:
                beta[m] -= beta[m^bit]
    g = [R.zero for _ in range((r-1)//2+1)]
    for m in range(1 << (r-2)):
        if not m & (m << 1):
            g[m.bit_count()] += beta[full^m]

    # Independent check at field orders (2,2), directly by Definitions 2.4,
    # 2.8 and 3.1. Rows are upper flats, so convolution reverses matrix order.
    N = len(types)
    mu = [[0]*N for _ in types]
    for i in range(N):
        mu[i][i] = 1
        for j in range(i):
            mu[i][j] = -sum(Z[i][k]*mu[k][j] for k in range(j,i))
    numeric_g = list(map(at22,g))
    for x in range(2,2+r):
        H = [1]
        for i in range(1,N):
            total = 0
            for j in range(i):
                revchi = sum(Z[i][k]*mu[k][j]*x**(rank[k]-rank[j])
                             for k in range(j,i+1))
                val, rem = divmod((-1)**(rank[i]-rank[j])*revchi, x-1)
                assert rem == 0
                total += val*H[j]
            H.append(total)
        assert H[-1] == sum(c*x**k*(1+x)**(r-1-2*k)
                              for k,c in enumerate(numeric_g))
    return g

def discriminant(g):
    if len(g) == 3:
        a,b,c = g
        return b*b-4*a*c
    a,b,c,d = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def slice_certificate(D, k):
    # k=0 means s=2; otherwise s=q^k. For the shared line D is independent of s.
    coeff = defaultdict(int)
    for (i,j),c in D.items():
        coeff[i+k*j] += int(c)*(2**j if k == 0 else 1)
    shifted = [sum(c*comb(i,h)*2**(i-h) for i,c in coeff.items() if i>=h)
               for h in range(max(coeff)+1)]
    if shifted[0] > 0 and min(shifted) >= 0:
        return ("positive on [2,infinity)", len(shifted)-1)
    p = Poly.from_dict({(i,):c for i,c in coeff.items() if c}, t, domain=ZZ)
    return ("value at 2; root isolators on [2,infinity)", p.eval(2),
            p.intervals(inf=2, eps=1/100 if False else ZZ(1)/ZZ(128))
            if False else p.intervals(inf=2))

def orthant_certificate(D):
    # Exact coefficients of D(2+u,2+v), using two binomial translations.
    mid, out = defaultdict(int), defaultdict(int)
    for (i,j),c in D.items():
        for h in range(i+1):
            mid[h,j] += int(c)*comb(i,h)*2**(i-h)
    for (h,j),c in mid.items():
        for k in range(j+1):
            out[h,k] += c*comb(j,k)*2**(j-k)
    nz = [c for c in out.values() if c]
    return (out[0,0], len(nz), sum(c<0 for c in nz), min(nz))

cases = [
    ("point 3,4 natural", 1,3,4,6,False),
    ("point 4,4 natural", 1,4,4,7,False),
    ("point 4,4 truncated", 1,4,4,6,False),
    ("point 4,4 deleted", 1,4,4,7,True),
    ("line 5,5 truncated", 2,5,5,7,False),
]
for name,d,a,b,r,delete in cases:
    g = compute(d,a,b,r,delete)
    D = discriminant(g)
    print(name, "gamma(2,2) =", list(map(at22,g)), flush=True)
    print("s=2 or shared line:", slice_certificate(D,0))
    if d == 1:
        print("rays (k,certificate):", [(k,slice_certificate(D,k)) for k in (1,2,3,4,8)])
    print("D(q+2,s+2): constant, #nonzero, #negative, least nonzero =",
          orthant_certificate(D), flush=True)
```
