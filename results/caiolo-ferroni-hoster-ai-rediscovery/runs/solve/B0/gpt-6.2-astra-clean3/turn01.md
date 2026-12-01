```python
from pathlib import Path
src = r'''
import math, itertools, random
import numpy as np
from functools import lru_cache
from math import comb
# Triangular rows count subflats per upper flat; first type is bottom, last type is top.
def gauss(n,k,q):
    if q==1: return comb(n,k)
    return math.prod(q**(n-i)-1 for i in range(k))//math.prod(q**(k-i)-1 for i in range(k))
def geom(r,q=1):
    return tuple(range(r+1)),[{j:gauss(i,j,q) for j in range(i+1)} for i in range(r+1)]
def trunc(P,r):
    R,C=P
    if r==R[-1]:return P
    ix=[i for i in range(len(R)) if R[i]<r]+[len(R)-1]
    d={i:j for j,i in enumerate(ix)}
    return tuple(min(r,R[i]) for i in ix),[{d[j]:v for j,v in C[i].items() if j in d} for i in ix]
def prod(P,Q,cap=None):
    R,C=P; S,D=Q
    r=R[-1]+S[-1] if cap is None else min(cap,R[-1]+S[-1])
    ij=[(i,j) for i,a in enumerate(R) for j,b in enumerate(S) if a+b<r]+[(len(R)-1,len(S)-1)]
    idx={v:k for k,v in enumerate(ij)}
    return tuple(min(r,R[i]+S[j]) for i,j in ij),[{idx[a,b]:v*w for a,v in C[i].items() for b,w in D[j].items() if (a,b) in idx} for i,j in ij]
def H(P):
    R,C=P; m=[]; pol=[]
    for i,(r,c) in enumerate(zip(R,C)):
        # aggregated signed Mobius numbers, row computed via (C^{-1} C)_{ij}=delta_{ij}
        row={i:1}
        for j in sorted(c,reverse=True):
            if j in row and row[j]:
                t=row[j]
                for k,v in C[j].items():
                    if k!=j: row[k]=row.get(k,0)-t*v
        m0=row.get(0,0)*(-1)**r
        h=[m0]+[0]*max(0,r-1)
        for j,v in row.items():
            d=r-R[j]
            if d>=2:
                w=v*(-1)**d
                for a,p in enumerate(pol[j]):
                    for b in range(1,d): h[a+b]+=w*p
        pol.append(h)
    return pol[-1]
def gamma(h):
    p=h[:];d=len(p)-1; out=[]
    for k in range(d//2+1):
        a=p[k];out.append(a)
        for i in range(d-2*k+1):p[k+i]-=a*comb(d-2*k,i)
    assert not any(p)
    return out
def roots(g):
    if len(g)<2 or g[-1]==0:return np.array([])
    scale=math.exp((math.log(g[0])-math.log(g[-1]))/(len(g)-1))
    v=[math.exp(math.log(a)-math.log(g[0])+i*math.log(scale)) if a else 0 for i,a in enumerate(g)]
    return np.roots(v[::-1])
'''
Path("dual_search.py").write_text(src)
from dual_search import *
for P in [trunc(geom(4),3),geom(6,5),prod(trunc(geom(5),3),trunc(geom(6),3))]:
    h=H(P); g=gamma(h);print(h,g,roots(g))
```

