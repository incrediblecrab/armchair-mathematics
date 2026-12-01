```python
from pathlib import Path
src = '''
from math import comb
from itertools import product
from functools import lru_cache
import numpy as np

def U(r,n):
    return tuple(range(r+1)), tuple(tuple(comb(i if i<r else n,j) if j<i else int(i==j) for j in range(i+1)) for i in range(r+1))

@lru_cache(None)
def gaussian(n,j,q):
    if j<0 or j>n: return 0
    if j==0 or j==n: return 1
    return gaussian(n-1,j-1,q)+q**j*gaussian(n-1,j,q)
def PG(r,q):
    return tuple(range(r+1)),tuple(tuple(gaussian(i,j,q) for j in range(i+1)) for i in range(r+1))

def trunc(A,r):
    R,L=A
    if r==R[-1]: return A
    I=[i for i,d in enumerate(R) if d<r]+[len(R)-1]
    return tuple(R[i] if i!=I[-1] else r for i in I),tuple(tuple(L[i][j] for j in I if j<=i) for i in I)

def prod(A,B,cap=None):
    R,L=A; S,N=B
    last=len(R)-1,len(S)-1
    if cap is None: cap=R[-1]+S[-1]
    IJ=sorted(((i,j) for i in range(len(R)) for j in range(len(S)) if R[i]+S[j]<cap),key=lambda p:R[p[0]]+S[p[1]])+[last]
    return tuple(R[i]+S[j] if (i,j)!=last else cap for i,j in IJ),tuple(tuple(L[i][a]*N[j][b] if a<=i and b<=j else 0 for a,b in IJ[:k+1]) for k,(i,j) in enumerate(IJ))

def calc(A):
    R,L=A; mus=[]; hs=[]
    for i,r in enumerate(R):
        # Row of inverse: inv(L)[i,:] = e_i - sum_{j<i} L[i,j]*inv(L)[j,:].
        v=[0]*i+[1]
        for j,c in enumerate(L[i][:-1]):
            if c:
                for k,x in mus[j]:
                    v[k]-=c*x
        mus.append([(k,c) for k,c in enumerate(v) if c])
        if r==0: hs.append([1]); continue
        d=[0]*(r+1)
        for k,m in mus[-1]:
            gap=r-R[k]
            if gap<2: continue
            c=(-1)**gap*m
            for b,h in enumerate(hs[k]):
                d[b+1]+=c*h
                d[b+gap]-=c*h
        h=[]; a=0
        for z in d[:r]:
            a+=z; h.append(a)
        h[0]+=(-1)**r*v[0]
        assert h==h[::-1]
        hs.append(h)
    return hs[-1]
def gamma(h):
    a=h.copy(); d=len(a)-1; g=[]
    for k in range(d//2+1):
        g.append(a[k])
        for j in range(d-2*k+1): a[k+j]-=g[-1]*comb(d-2*k,j)
    assert not any(a)
    return g
def score(g):
    if len(g)<3 or not g[-1]: return 1.0
    scale=(g[0]/g[-1])**(1/(len(g)-1))
    w=np.roots([(v/g[0])*scale**k for k,v in enumerate(g)][::-1])
    if max(abs(z.imag)/(1e-100+abs(z)) for z in w)>1e-7: return -1
    a=sorted(-z.real for z in w)
    return min((v-u)/(u+v) for u,v in zip(a,a[1:]))
'''
Path('dc_search.py').write_text(src)
from dc_search import *
for A in (U(3,4),prod(U(2,9),U(3,7)),PG(7,2),trunc(PG(10,3),8)):
    h=calc(A); g=gamma(h); print("h",h,"gamma",g,"root separation",score(g))
```

