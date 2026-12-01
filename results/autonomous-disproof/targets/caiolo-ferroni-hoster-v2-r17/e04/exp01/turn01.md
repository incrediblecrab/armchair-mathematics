```python
from functools import cache
from fractions import Fraction
from itertools import combinations
import sympy as sp

q = sp.Symbol("q")
Z = lambda c: sp.Poly(c, q, domain=sp.ZZ)
zero, one = Z(0), Z(1)

@cache
def gaussian(n, k):
    if k < 0 or k > n:
        return zero
    if k == 0 or k == n:
        return one
    return gaussian(n-1, k-1) + gaussian(n-1, k).shift(0)*Z(q**k)

@cache
def flags(r, mask):
    f, prev = one, 0
    for i in range(1, r):
        if mask & (1 << (i-1)):
            f *= gaussian(r-prev, i-prev)
            prev = i
    return f

def gamma(r, f):
    full = (1 << (r-1))-1
    beta = [f(j) for j in range(full+1)]
    for i in range(r-1):
        bit = 1 << i
        for j in range(full+1):
            if j & bit:
                beta[j] -= beta[j ^ bit]
    g = [zero]*((r-1)//2+1)
    for s in range(1 << (r-2)):
        if not (s & (s << 1)):
            g[s.bit_count()] += beta[full ^ s]
    return tuple(g)

@cache
def G(r):
    return gamma(r, lambda j: flags(r,j))

# Count lost flags in two disjoint steps. First discard every flag whose
# point was deleted. A collapsed line then supports exactly one remaining
# choice (the apex) if rank 1 is specified, and one choice if it is not.
for r in range(4,9):
    gp = gamma(r, lambda j: flags(r-1,j >> 1) if j & 1 else zero)
    gl = gamma(r, lambda j: flags(r-2,j >> 2) if j & 2 else zero)
    pad = lambda v: v + (zero,)*(len(G(r))-len(v))
    assert gp == pad(G(r-1)) and gl == pad((zero,)+G(r-2))
print("Flag inclusion-exclusion: verified symbolically over Z[q] in ranks 4 through 8.")

A,B,C = G(6)
a,b,c = G(5)
d,e = G(4)
print("G4,G5,G6 (constant first):")
for r in (4,5,6):
    print(r, tuple(sp.factor(p.as_expr()) for p in G(r)))

D = Z((q-1)**4)
vertices = [(zero,zero), (Z(q-1)*D,zero), (Z(q)*D,D)]
for i,(m,l) in enumerate(vertices):
    X,Y,W = A-m*a, B-m*b-l*d, C-m*c-l*e
    # A common negative evaluation separates the two roots at every
    # feasible parameter by affinity. Record exact shifted coefficients.
    sep = -(25*X - 10*Z(q)*Y + 4*Z(q**2)*W)
    slope = 2*d*Y - 4*e*X  # minus the ell derivative of the discriminant
    for name,p in (("-25*Gamma(-2q/5)",sep),("-partial_ell Delta",slope)):
        v = list(map(int,p.shift(2).all_coeffs()))
        print("vertex",i,name,"degree",p.degree(),"min shifted coefficient",min(v),
              "constant",v[-1],"all >= 0",all(k>=0 for k in v))

def ev(p,Q):
    return int(p.eval(Q))

# Exact lattice minimization. At fixed ell the discriminant is a convex
# integer quadratic in m: clamp its nearest stationary integer to the row.
# If the ell derivative is nonpositive on the triangle, all rows can
# instead be reduced to the q residue classes on ell=floor(m/q).
for Q in (2,3,4,5,7,8,9,11,13,16,17,19,23,29,31,64,127,256,1024):
    V = (Q-1)**4
    X,Y,W,aa,bb,cc,dd,ee = [ev(p,Q) for p in (A,B,C,a,b,c,d,e)]
    def disc(m,l):
        return (Y-bb*m-dd*l)**2-4*(X-aa*m)*(W-cc*m-ee*l)
    monotone = all(2*dd*(Y-bb*m-dd*l) >= 4*ee*(X-aa*m)
                   for m,l in ((0,0),((Q-1)*V,0),(Q*V,V)))
    if not monotone and Q>31:
        print("q",Q,"not row-enumerated; monotonicity unavailable")
        continue
    best = None
    def minimize_line(m0,l0,sm,sl,lo,hi):
        global best
        u,v,w = X-aa*m0, Y-bb*m0-dd*l0, W-cc*m0-ee*l0
        h,j,k = aa*sm, bb*sm+dd*sl, cc*sm+ee*sl
        p2 = j*j-4*h*k
        p1 = 4*(u*k+w*h)-2*v*j
        if p2>0:
            ns = (max(lo,min(hi,(-p1+p2)//(2*p2))),)
        else:
            ns = (lo,hi)
        for n in ns:
            m,l = m0+n*sm,l0+n*sl
            val = (disc(m,l),m,l)
            if best is None or val<best:
                best = val
    if monotone:
        for s in range(Q):
            minimize_line(s,0,Q,1,0,V-int(s>0))
    else:
        for l in range(V+1):
            minimize_line(0,l,1,0,Q*l,(Q-1)*V+l)
    delta,m,l = best
    print("q",Q,"global lattice min (Delta,m,ell)",best,
          "ell-monotone",monotone,"Gamma",
          (X-aa*m,Y-bb*m-dd*l,W-cc*m-ee*l))
    if delta<0:
        break
```
