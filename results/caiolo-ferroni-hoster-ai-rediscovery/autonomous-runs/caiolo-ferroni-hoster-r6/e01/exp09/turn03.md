```python
from functools import cache
from itertools import product
from math import comb, prod
import numpy as np

# Independent check from the incidence inverse (Props. 4.6-4.7).
# J[k] = (1+x+...+x^k)/(1+x)^k, in t=x/(1+x)^2.
J = [(1,), (1,)]
for k in range(2, 8):
    J.append(tuple((J[k-1][i] if i < len(J[k-1]) else 0)
                   - (J[k-2][i-1] if 1 <= i <= len(J[k-2]) else 0)
                   for i in range(k//2+1)))

@cache
def choices(f):
    r, s = f
    z = ((0,0), 1)
    if r == 1:
        return (z, (f,1))
    if r == 2:
        return (z, ((1,0),s), (f,1))
    N = s*s+s+1
    return (z, ((1,0),N), ((2,s+1),N), (f,1))

def lower(shape, active):
    for row in product(*(choices(f)[int(active):] for f in shape)):
        sub = tuple(sorted(f for f,w in row if f[0]))
        yield sub, sum(f[0] for f in sub), prod(w for f,w in row)

def accumulate(p, scale, a, b):
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            p[i+j] += scale*u*v

@cache
def augmented(shape):
    r = sum(f[0] for f in shape)
    if r == 0:
        return (1,)
    p = [0]*(1+r//2)
    for sub,k,w in lower(shape,False):
        d = r-k
        if d > 0:
            accumulate(p, (-1)**(d+1)*w, J[d], augmented(sub))
    return tuple(p)

def gamma(r, shape, active=False):
    p = [0]*(1+(r-1)//2)
    for sub,k,w in lower(shape,active):
        d = r-k
        if d > 0:
            accumulate(p, (-1)**(d+1)*w, J[d-1], augmented(sub))
    return p

def newton(v):
    c = v.copy()
    for ax in range(c.ndim):
        s = c.swapaxes(0,ax)
        for k in range(1,len(s)):
            s[k:] = s[k:]-s[k-1:-1]
    return c

def stats(label, v):
    c = newton(v)
    print(label, "origin",v.flat[0], "positive",np.count_nonzero(c>0),
          "negative",np.count_nonzero(c<0), "least positive",min(c[c>0]),
          "sum",sum(c.flat), flush=True)

# Degree bounds on gamma are (3,1,1). Include two-point lines.
G = np.empty((4,2,2,4),dtype=object)
for i,j,k in np.ndindex(4,2,2):
    G[i,j,k] = gamma(7,((3,2+i),(2,2+j),(2,2+k)))
a,b,c,d = (G[...,i] for i in range(4))
assert list(G[0,1,1]) == [32,1780,7527,2106]
print("rank 7 axes (q-2,a-2,b-2), origin gamma",list(G[0,0,0]))
stats("-125 gamma(-1/5)", -125*a+25*b-5*c+d)
stats("gamma(-1)", a-b+c-d)

# Sum over choices of exactly i active line factors and j active planes.
# This works for arbitrary multiplicities because i+j <= 5 for proper flats.
active = [(i,j) for i in range(6) for j in range(6-i)]
raw = np.empty((len(active),6,11,3),dtype=object)
for h,(i,j) in enumerate(active):
    for A,Q in np.ndindex(6,11):
        raw[h,A,Q] = gamma(6,((2,2+A),)*i+((3,2+Q),)*j,True)
for m0,n0 in [(2,1),(3,0),(0,2)]:
    weights = np.array([[[comb(m0+s,i)*comb(n0+t,j) for i,j in active]
                         for t in range(6)] for s in range(6)],dtype=object)
    G = (weights @ raw.reshape(len(active),-1)).reshape(6,6,6,11,3)
    if (m0,n0)==(2,1):
        assert list(G[0,0,1,0]) == [120,3073,5122]
    a,b,c = (G[...,i] for i in range(3))
    print("rank 6 axes (m-%d,n-%d,a-2,q-2); origin gamma"%(m0,n0),
          list(G[0,0,0,0]))
    stats("-4 gamma(-1/2)", -4*a+2*b-c)
```
