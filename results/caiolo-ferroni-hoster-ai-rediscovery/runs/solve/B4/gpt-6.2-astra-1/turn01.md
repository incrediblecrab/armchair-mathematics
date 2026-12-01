```python
from pathlib import Path
src = r'''
from math import comb, gcd
from functools import lru_cache
from itertools import product
import sympy as sp

class L:
    # D[i][j] counts flats of type j below a fixed flat of type i (inclusive).
    def __init__(self,r,D):
        self.r,self.D=r,D
    def trunc(self,k):
        if k==self.r[-1]: return self
        assert 1<=k<self.r[-1]
        ids=[j for j in range(len(self.r)) if self.r[j]<k]+[len(self.r)-1]
        idx={j:t for t,j in enumerate(ids)}
        return L([self.r[j] for j in ids[:-1]]+[k],
                 [{idx[b]:v for b,v in self.D[a].items() if b in idx} for a in ids])
    def times(A,B):
        n=len(B.r)
        return L([a+b for a in A.r for b in B.r],
           [{j*n+k:x*y for j,x in da.items() for k,y in db.items()} for da in A.D for db in B.D])
    def calc(self):
        mu=[]; H=[]
        for i,(r,d) in enumerate(zip(self.r,self.D)):
            m={i:1}
            for j in sorted((j for j in d if j<i),reverse=True):
                if not (v:=m.get(j,0)-d[j]): continue
                # Instead of computing mu(j,i) individually, invert the incidence-count matrix.
                # This loop is replaced below.
            m={i:1}
            for j in sorted(d,reverse=True):
                v=m.get(j,0)
                if v:
                    for k,u in self.D[j].items():
                        if k!=j: m[k]=m.get(k,0)-v*u
            mu.append(m)
            h=[0]*max(1,r)
            h[0]=abs(m.get(0,0))
            for j,v in m.items():
                gap=r-self.r[j]
                if gap<2 or not v: continue
                v=abs(v)
                for t,c in enumerate(H[j]):
                    for s in range(1,gap): h[t+s]+=v*c
            H.append(h)
        return H[-1]
def U(r,n):
    return L(list(range(r+1)),[{j:comb(i if i<r else n,j) for j in range(i)}|{i:1} for i in range(r+1)])
@lru_cache(None)
def gauss(n,k,q):
    if k==0 or k==n:return 1
    return gauss(n-1,k-1,q)+q**k*gauss(n-1,k,q)
def PG(r,q):
    return L(list(range(r+1)),[{j:gauss(i,j,q) for j in range(i+1)} for i in range(r+1)])
def gamma(h):
    h=h.copy(); r=len(h)-1; g=[]
    for i in range(r//2+1):
        a=h[i];g.append(a)
        for j in range(r-2*i+1):h[i+j]-=a*comb(r-2*i,j)
    assert not any(h),h
    return g
x=sp.Symbol("x")
def real(g):
    p=sp.Poly.from_list(g[::-1],x)
    return sum(k*f.count_roots(-sp.oo,0) for f,k in p.sqf_list()[1])==p.degree()
def lincheck(g):
    # Sturm's sequence, in descending degree order, with positive rescalings.
    a=list(reversed(g))
    while a and not a[0]:a.pop(0)
    if len(a)<=2:return True
    b=[c*(len(a)-1-i) for i,c in enumerate(a[:-1])]
    while len(b)>1:
        h=a
        for _ in range(len(a)-len(b)+1):
            t=h[0]; h=[v*b[0]-(b[j]*t if j<len(b) else 0) for j,v in enumerate(h)][1:]
            c=gcd(*h) if h else 1
            if c>1:h=[v//c for v in h]
        if not any(h):return True # remaining roots shared; check separately
        if h[0]>=0:return False
        a,b=b,[-v for v in h]
    return True
'''
src=src[:src.index('            m={i:1}')]+src[src.index('            m={i:1}',src.index('            m={i:1}')+1):]
Path("dcmsearch.py").write_text(src)
from dcmsearch import *
for A in (U(3,4),U(8,8),PG(7,3),PG(5,2).times(U(4,8)).trunc(8)):
    h=A.calc();g=gamma(h);print(h,g,lincheck(g),real(g))
```

