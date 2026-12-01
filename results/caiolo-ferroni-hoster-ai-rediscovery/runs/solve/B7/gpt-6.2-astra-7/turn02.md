```python
from pathlib import Path
src = '''
import itertools, math
from functools import lru_cache
import numpy as np
from math import comb

# N[i,j] counts flats of type j containing a fixed flat of type i.
class Lat:
    def __init__(self,r,N):
        self.r=np.array(r,dtype=int)
        self.N=np.asarray(N,dtype=object)
    def trunc(self,k):
        if k>=self.r[-1]: return self
        ix=np.where(self.r<k)[0]
        N=np.zeros((len(ix)+1,len(ix)+1),dtype=object)
        N[:-1,:-1]=self.N[np.ix_(ix,ix)]; N[:,-1]=1
        return Lat(list(self.r[ix])+[k],N)
    def prod(self,B,cut=1000):
        R=self.r[-1]+B.r[-1]
        cut=min(cut,R)
        pairs=sorted((self.r[i]+B.r[j],i,j) for i in range(len(self.r)) for j in range(len(B.r)) if self.r[i]+B.r[j]<cut)
        a=[i for _,i,_ in pairs]; b=[j for _,_,j in pairs]
        N=np.zeros((len(a)+1,len(a)+1),dtype=object)
        N[:-1,:-1]=self.N[np.ix_(a,a)]*B.N[np.ix_(b,b)]; N[:,-1]=1
        return Lat([d for d,_,_ in pairs]+[cut],N)
    def gamma(self):
        # Aggregate signed Mobius by inversion. H row follows by splitting a chain at its penultimate flat.
        R=int(self.r[-1]); n=len(self.r)
        if R<=1:return (1,)
        U=self.N.copy()
        for i in range(n-2,-1,-1):
            js=np.flatnonzero(self.N[i,i+1:])+i+1
            if len(js): U[i,i+1:]=-self.N[i,js]@U[js,i+1:]
        H=[[1]]
        for j in range(1,n):
            d=int(self.r[j]); h=[0]*d; h[0]=int((-1)**d*U[0,j])
            diff=[0]*(d+1)
            for i in np.flatnonzero(U[:j,j]):
                k=d-int(self.r[i])
                if k<2:continue
                v=int(U[i,j])*(-1)**k
                for l,f in enumerate(H[i]):
                    diff[l+1]+=v*f; diff[l+k]-=v*f
            a=0
            for l in range(d): a+=diff[l]; h[l]+=a
            H.append(h)
        h=H[-1]
        assert h==h[::-1]
        g=[]
        for i in range((R-1)//2+1):
            g.append(h[i]-sum(c*comb(R-1-2*j,i-j) for j,c in enumerate(g)))
        return tuple(g)

@lru_cache(None)
def gauss(n,k,q):
    if k==0 or k==n:return 1
    return gauss(n-1,k-1,q)+q**k*gauss(n-1,k,q)

def homogeneous(R,up):
    return Lat(list(range(R+1)),[[up(i,j) if j>=i else 0 for j in range(R+1)] for i in range(R+1)])

def PG(R,q):
    return homogeneous(R,lambda i,j:gauss(R-i,j-i,q))
def Unif(R,n):
    return homogeneous(R,lambda i,j:1 if j==R else comb(n-i,j-i))
def Part(R):
    @lru_cache(None)
    def stir(n,k):
        if n==k:return 1
        if not k:return 0
        return k*stir(n-1,k)+stir(n-1,k-1)
    return homogeneous(R,lambda i,j:stir(R+1-i,R+1-j))
def roots(g):
    return np.roots([c/max(g) for c in reversed(g)])
def score(g):
    z=sorted(roots(g),key=lambda x:x.real)
    if any(abs(v.imag)>1.e-7*abs(v) for v in z):return -1
    return min((abs((b-a)/(a+b)) for a,b in zip(z,z[1:])),default=1)
'''
Path("cfh_search.py").write_text(src)
from cfh_search import *
print("U(3,4), partitions, Boolean:",Unif(3,4).gamma(),Part(5).gamma(),Unif(5,5).gamma())
best=(2,None); count=0
for R in [5,6,7,8,9]:
    for s in range(2,R+1):
        for q in [2,5,31,1009]:
            for n in sorted(set([1,2,4,8,32,max(1,q**(s//2)),q**s])):
                if s+n<R:continue
                M=PG(s,q).prod(Unif(min(n,R),n),R)
                g=M.gamma(); sc=score(g); count+=1
                if sc<best[0]: best=(sc,(R,s,q,n,g))
                if sc<0:
                    print("candidate",best);raise SystemExit
print("searched",count,"closest",best)
```
