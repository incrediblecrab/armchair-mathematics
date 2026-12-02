```python
from functools import cache
from itertools import product
from math import comb, prod
import numpy as np

# Independent incidence-inverse computation. Write H*=F U, U_st=(-x)^d.
# Then (F^-1)_st=(-1)^d [d+1]_x, where [k]_x=1+...+x^(k-1).
# In gamma coordinates t=x/(1+x)^2, J_d=[d+1]_x/(1+x)^d.
J = [(1,), (1,)]
for d in range(2, 8):
    p = list(J[-1]) + [0]
    for k,c in enumerate(J[-2]):
        p[k+1] -= c
    while p[-1] == 0:
        p.pop()
    J.append(tuple(p))

def add_product(out, n, p, q):
    for i,c in enumerate(p):
        for j,b in enumerate(q):
            out[i+j] += n*c*b

@cache
def lower(f):
    r,s = f
    one = ((0,0),1)
    if r == 1:
        return (one,(f,1))
    if r == 2:
        return (one,((1,0),s),(f,1))
    N = s*s+s+1
    return (one,((1,0),N),((2,s+1),N),(f,1))

def subflats(shape, active):
    for row in product(*(lower(f)[int(active):] for f in shape)):
        yield (tuple(sorted(f for f,w in row if f[0])), prod(w for f,w in row))

@cache
def augmented(shape):
    r = sum(f[0] for f in shape)
    if not r:
        return (1,)
    p = [0]*(r//2+1)
    for sub,count in subflats(shape,False):
        d = r-sum(f[0] for f in sub)
        if d:
            add_product(p, (-1)**(d+1)*count, J[d], augmented(sub))
    return tuple(p)

def gamma_contribution(r,shape,active):
    # F_top + sum_{w<top} F_w (-x)^d, eliminating F_top via F^-1.
    p = [0]*((r-1)//2+1)
    for sub,count in subflats(shape,active):
        d = r-sum(f[0] for f in sub)
        if d>0:
            add_product(p, (-1)**(d+1)*count, J[d-1], augmented(sub))
    return p

def certificate(label,G):
    z = G.ndim-1
    coeff = G.copy()
    for axis in range(z):
        v = coeff.swapaxes(axis,0)
        for k in range(1,len(v)):
            v[k:] = v[k:] - v[k-1:-1]
    if G.shape[-1]==4:
        a,b,c,d = (coeff[...,i] for i in range(4))
        cols = [a, -125*a+25*b-5*c+d, a-b+c-d, d]
    else:
        a,b,c = (coeff[...,i] for i in range(3))
        cols = [a, -4*a+2*b-c, c]
    print(label, "grid",G.shape[:-1],"origin gamma", list(G[(0,)*z]))
    for col in cols:
        print("  origin, #negative, #positive, least positive, sum:",
              col[(0,)*z], np.count_nonzero(col<0), np.count_nonzero(col>0),
              min(col[col>0]), sum(col.flat))
    print(flush=True)

# Degree bounds for gamma itself are (3,1,1) in (q,a,b).
G = np.empty((4,2,2,4),dtype=object)
for i,j,k in np.ndindex(G.shape[:-1]):
    G[i,j,k] = gamma_contribution(7,((3,2+i),(2,3+j),(2,3+k)),False)
assert list(G[0,0,0]) == [32,1780,7527,2106]
certificate("rank 7",G)

# For rank six group the proper flats by the subset of factors with
# positive local rank. This gives the raw binom(m,i)binom(n,j) expansion.
active = [(i,j) for i in range(6) for j in range(6-i)]
raw = np.empty((len(active),6,11,3),dtype=object)
for A,Q in product(range(6),range(11)):
    for h,(i,j) in enumerate(active):
        raw[h,A,Q] = gamma_contribution(6,((2,3+A),)*i+((3,2+Q),)*j,True)
for m0,n0 in [(2,1),(3,0),(0,2)]:
    weights = np.array([[[comb(m0+u,i)*comb(n0+v,j) for i,j in active]
                         for v in range(6)] for u in range(6)], dtype=object)
    G = (weights @ raw.reshape(len(active),-1)).reshape(6,6,6,11,3)
    if (m0,n0)==(2,1):
        assert list(G[0,0,0,0]) == [120,3073,5122]
    certificate("rank 6, multiplicity origin "+str((m0,n0)),G)
```
