```python
from itertools import product
from math import comb, prod
from functools import cache
from fractions import Fraction
import numpy as np
import sympy as sp

def capacities(r):
    s, p, e = (4, 6, 8) if r == 8 else (3, 5, 6)
    return [0 if not J else s if J.bit_count() == 1 else
            (e if J == 12 else p) if J.bit_count() == 2 else r
            for J in range(16)]

@cache
def template(r):
    P = capacities(r)
    assert all(P[i] + P[j] >= P[i | j] + P[i & j]
               for i in range(16) for j in range(16))
    s = P[1]
    outside = [[i for i in range(4) if not (J >> i & 1)] for J in range(16)]
    @cache
    def rk(b):
        return min(p + sum(b[i] for i in I) for p, I in zip(P, outside))
    flats = sorted((rk(b), b) for b in product(range(s+1), repeat=4)
                   if all(rk(b[:i]+(v+1,)+b[i+1:]) > rk(b)
                          for i, v in enumerate(b) if v < s))
    below = []
    for j, (h, b) in enumerate(flats):
        row = []
        for k, (l, a) in enumerate(flats[:j]):
            if l == 0 or l >= h or not all(v <= w for v, w in zip(a, b)):
                continue
            fixed = prod(comb(w, v) for v, w in zip(a, b) if w < s)
            free = tuple((i, v) for i, (v, w) in enumerate(zip(a, b))
                         if w == s and 0 < v < s)
            row.append((k, 1 << (l-1), fixed, free))
        below.append(row)
    assert flats[-1] == (r, (s,)*4)
    return s, flats, below

def gamma(r, N):
    s, flats, below = template(r)
    B = {(i,k): comb(n,k) for i,n in enumerate(N) for k in range(s)}
    flags, mu = [], []
    for (h,b), row in zip(flats, below):
        f = [1] + [0]*((1 << max(0,h-1))-1)
        m = -1 if h else 1
        for k, bit, fixed, free in row:
            w = fixed * prod(B[t] for t in free)
            m -= w*mu[k]
            for mask, a in enumerate(flags[k]):
                f[bit+mask] += w*a
        flags.append(f)
        mu.append(m)
    beta = flags[-1].copy()
    for i in range(r-1):
        bit = 1 << i
        for j in range(len(beta)):
            if j & bit:
                beta[j] -= beta[j ^ bit]
    assert min(beta) >= 0
    full = len(beta)-1
    g = [0]*4
    for S in range(1 << (r-2)):
        if not (S & (S << 1)):
            g[S.bit_count()] += beta[full ^ S]
    assert g[0] == (-1)**r * mu[-1]
    return tuple(g)

def disc(a,b,c,d):
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def stats(A):
    vals = [int(x) for x in A.flat]
    return dict(pos=sum(x>0 for x in vals), neg=sum(x<0 for x in vals),
                zero=vals.count(0), constant=vals[0], min_nonzero=min(x for x in vals if x))

def separators(G):
    # For q>0 evaluate q.denominator**3 * C(-q), coefficientwise
    # in the shifted size parameters. A strict constant term is enough.
    candidates = sorted({Fraction(i,j) for i in range(1,33) for j in range(1,65)},
                        key=lambda f:(f.numerator+f.denominator,f))
    def cert(q,sign):
        p,v = q.numerator,q.denominator
        A = sign*(v**3*G[0]-p*v*v*G[1]+p*p*v*G[2]-p**3*G[3])
        return A if A.flat[0]>0 and (A>=0).all() else None
    for u in candidates:
        A = cert(u,-1)
        if A is not None:
            for v in candidates:
                if v<=u:
                    continue
                B = cert(v,1)
                if B is not None:
                    return str(u), str(v), [stats(T) for T in (G[0], A, B, G[3])]
    return None

u = sp.symbols("u")
R8 = [gamma(8,(n,n,4,4)) for n in range(5,12)]
print("rank 8, gamma coefficients in ascending order, n=5..11:", R8, flush=True)
G8 = []
for vals in zip(*R8):
    vals = list(vals)
    poly = 0
    for j in range(7):
        poly += vals[0]*prod(u-i for i in range(j))/sp.factorial(j)
        vals = [b-a for a,b in zip(vals, vals[1:])]
    G8.append(sp.Poly(poly,u))
assert tuple(int(P.eval(8)) for P in G8) == gamma(8,(13,13,4,4))
D8 = disc(*G8)
print("rank 8, shift u=n-5; discriminant degree and coefficients' signs:",
      D8.degree(), stats(np.array(D8.all_coeffs()[::-1],dtype=object)))
if any(x<0 for x in D8.all_coeffs()):
    print("rank 8 discriminant root intervals, u>=0:",
          D8.intervals(inf=0,eps=sp.Rational(1,1000)))
scale = int(sp.ilcm(*[v.q for P in G8 for v in P.all_coeffs()]))
C8 = [np.array([int(scale*P.nth(i)) for i in range(7)],dtype=object) for P in G8]
print("rank 8 separator certificate; scale",scale,separators(C8),flush=True)

grid = np.empty((3,3,3,3,4),dtype=object)
for I in product(range(3),repeat=4):
    grid[I] = gamma(7,tuple(3+i for i in I))
print("rank 7 gamma at (3,3,3,3), (4,4,5,5), (3,5,4,5):",
      grid[0,0,0,0].tolist(),grid[1,1,2,2].tolist(),grid[0,2,1,2].tolist(),flush=True)
for axis in range(4):
    T = np.moveaxis(grid,axis,0)
    a,b,c = T.copy()
    T[0],T[1],T[2] = 2*a,4*b-3*a-c,a-2*b+c
G7 = [grid[...,i] for i in range(4)]  # coefficients of 16*C in u_i=N_i-3
for N in [(6,6,9,9),(9,4,7,12)]:
    weights = np.array([prod((n-3)**k for n,k in zip(N,I))
                        for I in product(range(3),repeat=4)],dtype=object).reshape((3,)*4)
    assert tuple((P*weights).sum() for P in G7) == tuple(16*x for x in gamma(7,N))
print("rank 7 separator certificate; scale 16:",separators(G7),flush=True)

def mul(A,B):
    if A.size>B.size:
        A,B = B,A
    out = np.zeros(tuple(a+b-1 for a,b in zip(A.shape,B.shape)),dtype=object)
    for I in np.ndindex(A.shape):
        if A[I]:
            out[tuple(slice(i,i+n) for i,n in zip(I,B.shape))] += A[I]*B
    return out

a,b,c,d = G7
bc,ad,ac,bb,cc,bd = [mul(x,y) for x,y in [(b,c),(a,d),(a,c),(b,b),(c,c),(b,d)]]
D7 = mul(bc,bc)-4*mul(ac,cc)-4*mul(bb,bd)-27*mul(ad,ad)+18*mul(ad,bc)
assert D7[(0,)*4] == 16**4*disc(*gamma(7,(3,)*4))
print("rank 7 discriminant of 16*C, four independent shifts N_i-3:",stats(D7))
print("template profile counts by rank:",
      {r:[sum(h==i for h,_ in template(r)[1]) for i in range(r+1)] for r in (8,7)})
```
