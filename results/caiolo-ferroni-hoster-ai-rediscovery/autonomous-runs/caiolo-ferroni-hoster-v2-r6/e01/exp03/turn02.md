```python
from itertools import product
from math import comb, prod
from fractions import Fraction
import numpy as np

# Remove the equal-size restrictions at rank 6. Compute H* directly from
# the defining kernel on the 3^4 grid for four independent block sizes.
r, s = 6, 3
p = [0 if not J else s if J.bit_count() == 1 else
     r-1 if J.bit_count() == 2 and J != 12 else r for J in range(16)]
counts = list(product(range(s+1), repeat=4))
rk = {a:min(p[J] + sum(v for i,v in enumerate(a) if not (J>>i)&1)
            for J in range(16)) for a in counts}
flat = sorted((a for a in counts if all(
    v == s or rk[a[:i]+(v+1,)+a[i+1:]] > rk[a] for i,v in enumerate(a))),
    key=rk.get)
rank = list(map(rk.get, flat))
edges = [[] for _ in flat]
for j,b in enumerate(flat):
    for i,a in enumerate(flat[:j]):
        if all(u <= v for u,v in zip(a,b)):
            active = tuple((k,u,v) for k,(u,v) in enumerate(zip(a,b)) if u < v < s)
            edges[i].append((j, rank[j]-rank[i], active))

def gamma(N):
    choices = {(k,u,v):comb(n-u,v-u) for k,n in enumerate(N)
               for v in range(s) for u in range(v)}
    W = [[(j,d,prod(choices[t] for t in active)) for j,d,active in row] for row in edges]
    # With Z_t[A,B]=t^d on comparable flats, the kernel is Z_{-x}^{-1}Z_{-1}.
    # The matrix multiplying H* after clearing the inverse has entries
    # (-1)^d (1+x+...+x^d). Solve only the top column modulo x^3.
    H = [None]*len(flat)
    for i in reversed(range(len(flat))):
        gap = r-rank[i]
        h = [(-1)**gap if e == gap else 0 for e in range(3)]
        for j,d,w in W[i]:
            a,b,c = H[j]
            u = (-1)**d * w
            h[0] -= u*a
            h[1] -= u*(a+b)
            h[2] -= u*(c+b+(a if d >= 2 else 0))
        H[i] = h
    a,b,c = H[0]
    g1 = b-5*a
    return (a,g1,c-10*a-3*g1)

def disc(g):
    a,b,c = g
    return b*b-4*a*c if c else 1

I = list(product(range(3), repeat=4))
C = np.empty((3,3,3,3,3), dtype=object)
for idx in I:
    C[idx] = gamma(tuple(s+k for k in idx))
assert tuple(C[(0,)*4]) == (457,15581,30162)
for axis in range(4):
    V = np.moveaxis(C,axis,0)
    d = V.copy()
    for j in range(3):
        V[j] = d[0]
        d = d[1:]-d[:-1]

def interp(N):
    return tuple(sum(int(C[idx][j])*prod(comb(n-s,k) for k,n in zip(idx,N))
                     for idx in I) for j in range(3))

for N in [(3,3,3,3),(11,11,16,16),(3,17,5,21)]:
    g = gamma(N)
    assert interp(N) == g
    print("sizes, G ascending, discriminant:",N,g,disc(g))
rows = [tuple(map(int,C[idx])) for idx in I if any(C[idx])]
print("independent rank-6 nonzero Newton polynomials:",len(rows))
def witness(t,sign):
    a,b = t.numerator,t.denominator
    vals = [sign*(u*b*b+v*a*b+w*a*a) for u,v,w in rows]
    return (str(t),sign,min(vals),vals[0],vals.count(0))
cert = [witness(Fraction(t),sgn) for t,sgn in [('0',1),('-1/3',-1),('-1',1)]]
print("argument, sign, minimum signed cleared coefficient, signed base, zeros:",cert)
if not all(e[2]>=0 and e[3]>0 for e in cert):
    points = sorted({Fraction(-a,b) for a in range(1,81) for b in range(1,81)},reverse=True)
    mid = [t for t in points if (e:=witness(t,-1))[2]>=0 and e[3]>0]
    end = [t for t in points if mid and t<max(mid) and
           (e:=witness(t,1))[2]>=0 and e[3]>0]
    if end:
        v = min(end,key=lambda t:abs(t.numerator)+t.denominator)
        u = min((t for t in mid if t>v),key=lambda t:abs(t.numerator)+t.denominator)
        print("alternative:",witness(u,-1),witness(v,1))
```
