```python
from pathlib import Path
w=Path("/tmp/cfh_search_35pn7epq")
(w/"search.py").write_text(r'''
import math, itertools, random
from functools import lru_cache
import numpy as np
from math import comb, gcd
from collections import Counter

# Ranks and the unsigned Mobius matrix aggregated over lower-flat orbits.
class Mat:
 def __init__(self,r,U):
    self.r=list(r); self.U=np.array(U,dtype=object)
 def zeta(self):
    Z=np.zeros_like(self.U)
    for i,r in enumerate(self.r):
        Z[i,i]=1
        for j in range(i):
            if self.U[i,j]: Z[i,:j+1] -= ((-1)**(r-self.r[j])*self.U[i,j])*Z[j,:j+1]
    return Z
 def trunc(self,rank):
    if rank==self.r[-1]: return self
    I=[i for i,r in enumerate(self.r) if r<rank]
    ix=I+[len(self.r)-1]
    U=self.U[np.ix_(ix,ix)].copy()
    Z=self.zeta()[-1]
    row=U[-1].copy()
    for j in I:
        U[-1,I.index(j)]=sum((-1)**(rank-self.r[k]+1)*Z[k]*self.U[k,j] for k in I if k>=j)
    return Mat([self.r[i] for i in I]+[rank],U)
 def prod(self,B):
    return Mat([i+j for i in self.r for j in B.r],np.kron(self.U,B.U))
 def H(self):
    H=[]
    for i,r in enumerate(self.r):
        h=[0]*max(r,1); h[0]=int(self.U[i,0])
        for j in range(i):
            d=r-self.r[j]
            if d<2 or not self.U[i,j]:continue
            u=int(self.U[i,j])
            for k,a in enumerate(H[j]):
                for s in range(1,d): h[k+s]+=u*a
        H.append(h)
    return H[-1]

def byrank(Z):
    n=len(Z)
    U=np.eye(n,dtype=object)
    for i in range(n):
        for j in range(i):
            if Z[i][j]:
                U[i,:j+1]+=((-1)**(i-j+1)*int(Z[i][j]))*U[j,:j+1]
    return Mat(range(n),U)

@lru_cache(None)
def gauss(n,k,q):
    if k==0 or k==n:return 1
    return gauss(n-1,k-1,q)+q**k*gauss(n-1,k,q)

@lru_cache(None)
def G(r,q=1):
    return byrank([[gauss(i,j,q) for j in range(i+1)] for i in range(r+1)])

@lru_cache(None)
def AG(r,q):
    return byrank([[1]+[q**(i-j)*gauss(i-1,j-1,q) for j in range(1,i+1)] for i in range(r+1)])

@lru_cache(None)
def unif(r,n):
    return byrank([[comb(i if i<r else n,j) if j<i else 1 for j in range(i+1)] for i in range(r+1)])

def gamma(h):
    assert h==h[::-1],h
    d=len(h)-1; a=h[:d//2+1]
    for i in range(len(a)):
        for j in range(i+1,len(a)):
            a[j]-=a[i]*comb(d-2*i,j-i)
    return a

def prim(a):
    while a and not a[-1]: a.pop()
    if a:
        g=math.gcd(*a)
        if g>1: a=[v//g for v in a]
    return a

# Signed, primitive pseudo-remainder Sturm sequence on (-infinity,0).
def rr(a):
    p=prim(list(a)); d=len(p)-1
    if d<=1:return True
    b=prim([i*p[i] for i in range(1,len(p))])
    inf=[];zero=[]
    def record(f):
        inf.append((1 if f[-1]>0 else -1)*(-1)**(len(f)-1))
        if f[0]:zero.append(1 if f[0]>0 else -1)
    record(p)
    while b:
        record(b); t=p[:]; l=abs(b[-1]);sg=1 if b[-1]>0 else -1
        while len(t)>=len(b):
            k=len(t)-len(b); c=t[-1]*sg; t=[x*l for x in t]
            for j in range(len(b)):t[j+k]-=c*b[j]
            t=prim(t)
        p,b=b,[-x for x in t]
    var=lambda s:sum(x!=y for x,y in zip(s,s[1:]))
    return var(inf)-var(zero)==d-(len(p)-1) and (len(p)==1 or rr(p if p[-1]>0 else [-v for v in p]))

def check(M,name):
    h=M.H(); a=gamma(h)
    if not rr(a):
        print('FOUND',name,h,a,flush=True)
        raise RuntimeError('found')
    return a

''')
import sys
sys.path.insert(0,str(w))
from search import *
for M,name in [(unif(3,4),'U34'),(G(6,2),'PG'),(AG(6,2),'AG'),(G(3,2).prod(G(4,3)).trunc(6),'T(PG+PG)')]:
 print(name,M.H(),check(M,name))
print('Sturm spot-check', [rr(a) for a in [[1,2,1],[1,1,1],[4,19,23],[1,6,12,8],[6,5,1]]])
```
