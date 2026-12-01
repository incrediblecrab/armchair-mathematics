```python
from pathlib import Path
src = '''
import itertools, math, random, functools
import numpy as np
from math import comb
from functools import lru_cache

@lru_cache(None)
def gb(n,k,q):
    if k==0 or k==n: return 1
    if k<0 or k>n: return 0
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

# A table row counts the flats of each type in a flat of the row type.
def ranked(rows):
    return [dict((j,v) for j,v in enumerate(row) if v) for row in rows]

def geom(r,q=1):
    return list(range(r+1)),ranked([[gb(i,j,q) for j in range(i+1)] for i in range(r+1)])

def affine(r,q):
    return list(range(r+1)),ranked([[1]+[q**(i-j)*gb(i-1,j-1,q) for j in range(1,i+1)] for i in range(r+1)])

def trunc(P,r):
    a,B=P
    if r>=a[-1]: return P
    assert r>0
    L=[i for i in range(len(a)) if a[i]<r]+[len(a)-1]
    inds={i:j for j,i in enumerate(L)}
    return [a[i] for i in L[:-1]]+[r],[{inds[j]:v for j,v in B[i].items() if j in inds} for i in L]

def prod(P,Q,r=None):
    a,B=P; b,C=Q
    if r is None or r>a[-1]+b[-1]: r=a[-1]+b[-1]
    L=[(i,j) for i in range(len(a)) for j in range(len(b)) if a[i]+b[j]<r]+[(len(a)-1,len(b)-1)]
    inds={v:i for i,v in enumerate(L)}
    return [a[i]+b[j] for i,j in L[:-1]]+[r],[{inds[k,l]:u*v for k,u in B[i].items() for l,v in C[j].items() if (k,l) in inds} for i,j in L]

def uniform(r,n):
    return list(range(r+1)),ranked([[comb(i,j) for j in range(i+1)] for i in range(r)]+[[comb(n,j) for j in range(r)]+[1]])

def inverse(B):
    K=[]
    for i,b in enumerate(B):
        c={i:1}
        for j,u in b.items():
            if j!=i:
                for k,v in K[j].items():
                    c[k]=c.get(k,0)-u*v
        K.append(c)
    return K

def H(P):
    a,B=P; K=inverse(B)
    h=[[1]]
    for i in range(1,len(a)):
        v=[0]*a[i]
        v[0]=abs(K[i][0])
        for j,c in K[i].items():
            d=a[i]-a[j]
            if d<2: continue
            c=abs(c)
            for k,t in enumerate(h[j]):
                for l in range(k+1,k+d):
                    v[l]+=c*t
        h.append(v)
    return h[-1]

def gamma(h):
    d=len(h)-1
    assert h==h[::-1]
    g=[]
    for j in range(d//2+1):
        g.append(h[j]-sum(g[i]*comb(d-2*i,j-i) for i in range(j)))
    return g

def rmetric(g):
    if len(g)<3: return 1
    a=np.array([v/g[0] for v in g])
    if not a[-1]: return 1
    s=a[-1]**(-1/(len(g)-1))
    roots=np.roots((a*s**np.arange(len(g)))[::-1])
    if max(abs(x.imag) for x in roots)>1e-5:
        return -max(abs(x.imag)/(1e-9+abs(x)) for x in roots)
    xs=sorted(abs(x.real) for x in roots)
    return min((y-x)/y for x,y in zip(xs,xs[1:]))

def sturm(g):
    import sympy as sp
    x=sp.Symbol("x")
    p=sp.Poly.from_list(g[::-1],x)
    return [(f.degree(),f.count_roots(-sp.oo,0),e) for f,e in p.sqf_list()[1]]
'''
Path('mat.py').write_text(src)
from mat import *
best=(2,None)
for r in range(5,16):
    for name,p in [('B',geom(r)),('PG2',geom(r,2)),('AG3',affine(r,3)),('PG100',geom(r,100)),('U',uniform(r,2*r))]:
        g=gamma(H(p)); m=rmetric(g)
        if m<best[0]: best=m,(name,r)
        if r in [5,9,15]: print(r,name,round(m,4),g[:3] if r==5 else '')
print('closest',best)
```

