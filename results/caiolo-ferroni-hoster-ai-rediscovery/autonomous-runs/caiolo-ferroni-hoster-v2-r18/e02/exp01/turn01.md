```python
from functools import cache
from math import comb
from fractions import Fraction
from itertools import product
from sympy import primerange

@cache
def gauss(n, k, q):
    if k < 0 or k > n:
        return 0
    if k == 0:
        return 1
    return gauss(n-1, k-1, q) + q**k * gauss(n-1, k, q)

def add_interval(out, f, length, weight):
    for i, c in enumerate(f):
        for h in range(length):
            out[i+h] += c * weight

# F = B^{-1}, B_uv = (-1)^d (1+x+...+x^d).
# Compute the bottom row by F B = I, so grouping only requires
# counts of LOWER flats inside each individual upper flat.
@cache
def F(a, j, q):
    r = a+j
    if not r:
        return (1,)
    out = [0]*(r+1)
    for i, k in product(range(a+1), range(j+1)):
        d = r-i-k
        if d:
            add_interval(out, F(i,k,q), d+1,
                         (-1)**(d+1) * gauss(a,i,q) * comb(j,k))
    return tuple(out)

def gamma(f):
    assert len(f) == 6 and list(f) == list(reversed(f))
    A = f[0]
    B = f[1]-5*A
    return (A, B, f[2]-10*A-3*B)

@cache
def base_columns(q):
    # H* = F Z(-x). Eliminate F_{0,top} by FB=I:
    # each proper flat contributes (-1)^(d+1) [d]_x F_{0,flat}.
    cols = []
    for j in range(6):
        out = [0]*6
        for a in range(6-j):
            d = 6-a-j
            add_interval(out, F(a,j,q), d,
                         (-1)**(d+1)*gauss(6,a,q))
        cols.append(gamma(out))
    return tuple(cols)

@cache
def delta(s):
    # Rank-five flat: replace C(s,5) Boolean intervals by one U(5,s).
    out = [0]*6
    for k in range(5):
        d = 5-k
        add_interval(out, F(0,k,2), d+1, (-1)**(d+1)*comb(s,k))
    return gamma([c-comb(s,5)*v for c,v in zip(out,F(0,5,2))])

def base(q,n):
    cols = base_columns(q)
    ns = [comb(n,j) for j in range(6)]
    return tuple(sum(w*col[i] for w,col in zip(ns,cols)) for i in range(3))

def plus(g,v,b):
    return tuple(x+b*y for x,y in zip(g,v))

def disc(g):
    a,b,c = g
    return b*b-4*a*c

def polar(g,h):
    a,b,c = g
    u,v,w = h
    return b*v-2*(a*w+c*u)

def minimum(q,p,s):
    g,v,L = base(q,p*s), delta(s), p**5
    k,h = disc(v), polar(g,v)
    candidates = {0,L}
    if k > 0 and 0 < -h < k*L:
        m = (-h)//k
        candidates.update((m,m+1))
    D,b = min((disc(plus(g,v,b)),b) for b in candidates)
    return D,b,plus(g,v,b),len(candidates)>2

primes = list(primerange(7,128)) + [257,1009,65537]
qs = sorted({q**e for q in primerange(2,100) for e in range(1,11)
             if q**e<=1024} | {1009,65537})
best = near = None
counts = [0,0,0,0]
negative = None
for p in primes:
    ss = range(6,p+1) if p<=127 else sorted({6,7,11,p//8,p//4,p//2,p-1,p})
    for s,q in product(ss,qs):
        D,b,g,interior = minimum(q,p,s)
        counts[0] += 1
        counts[1] += interior
        counts[2] += b==0
        counts[3] += b==p**5
        a,B,c = g
        assert min(a,B,c)>0
        key = (D,q,p,s,b,g)
        if best is None or key<best:
            best=key
        if near is None or D*near[1] < near[0]*B*B:
            near=(D,B*B,q,p,s,b,g)
        if D<0 and negative is None:
            negative=key
print("triples, interior vertices, left minima, right minima:",counts)
print("minimum (D,q,p,s,b,gamma):",best)
print("smallest D/B^2 among the minimizing b's:",Fraction(*near[:2]),near[2:])
print("negative:",negative)
print("q=2,p=7,s=6: G0, G1-G0, minimizer:",
      base(2,42),delta(6),minimum(2,7,6))

# Family-wide certificate attempt: write b=lambda*p^5. D(b) in the
# quadratic Bernstein basis has coefficients D0, polar(G0,Gmax), Dmax.
# Test these in the binomial basis of q-2, p-s, s-6. Degree bounds:
# q <= 30 (a projective flag has degree <= 15), p-s <= 10,
# s-6 <= 20 (p*s and p^5*delta(s) after p=s+(p-s)).
import numpy as np
shape=(31,11,21,3)
grid=np.empty(shape,dtype=object)
for i,j,k in product(range(31),range(11),range(21)):
    q,s=i+2,k+6
    p=s+j
    l=base(q,p*s)
    r=plus(l,delta(s),p**5)
    grid[i,j,k,:]=(disc(l),polar(l,r),disc(r))
for axis in range(3):
    vals=np.moveaxis(grid,axis,0)
    work=vals.copy()
    for i in range(vals.shape[0]):
        vals[i]=work[0]
        if len(work)>1:
            work=work[1:]-work[:-1]
for h,name in enumerate(("D0","polar","Dmax")):
    v=grid[:,:,:,h]
    negs=np.argwhere(v<0)
    print(name,"constant",v[0,0,0],"positive",np.count_nonzero(v>0),
          "negative",len(negs),"first negatives",
          [(tuple(map(int,idx)),v[tuple(idx)]) for idx in negs[:3]])
```
