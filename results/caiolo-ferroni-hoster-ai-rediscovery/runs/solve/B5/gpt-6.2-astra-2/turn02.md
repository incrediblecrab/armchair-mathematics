```python
from pathlib import Path
src = r'''
import math, itertools, random
import numpy as np
from math import comb
from functools import lru_cache

# Z[j,i] counts flats of type i below a fixed flat of type j; B=Z^{-1}.
# Types need only have uniform lower type counts. Aggregation commutes with
# incidence-algebra inversion, so B gives the aggregated Mobius numbers.
class L:
 def __init__(self,r,Z,B=None):
    self.r=np.array(r,int); self.Z=np.array(Z,dtype=object)
    if B is None:
        B=np.eye(len(r),dtype=object)
        for j in range(1,len(r)):
            ix=np.flatnonzero(self.Z[j,:j])
            if len(ix): B[j,:j]=-self.Z[j,ix]@B[ix,:j]
    self.B=B
 def times(self,Q):
    return L((self.r[:,None]+Q.r).flatten(),np.kron(self.Z,Q.Z),np.kron(self.B,Q.B))
 def trunc(self,k):
    if k==self.r[-1]: return self
    assert 0<k<self.r[-1]
    ix=np.r_[np.flatnonzero(self.r<k),len(self.r)-1]
    r=self.r[ix];r[-1]=k
    Z=self.Z[np.ix_(ix,ix)];B=self.B[np.ix_(ix,ix)]
    B[-1,:-1]=-Z[-1,:-1]@B[:-1,:-1]
    return L(r,Z,B)
 def H(self):
    h=[]; rank=self.r.tolist()
    for j,d in enumerate(rank):
        # Theorem 4.1, grouping by the final jump. Store only the lower
        # half; symmetry reconstructs the other half for subsequent jumps.
        row=[abs(self.B[j,0])]+[0]*((d-1)//2)
        for i in np.flatnonzero(self.B[j,:j]):
            gap=d-rank[i]
            if gap<2:continue
            u=abs(self.B[j,i]); v=h[i];s=0
            for k in range(1,len(row)):
                if k<=len(v):s+=v[k-1]
                if 0<=k-gap<len(v):s-=v[k-gap]
                row[k]+=s*u
        h.append(row+(row[-2::-1] if d%2 else row[::-1]) if d else [1])
    return h[-1]

def gamma(h):
 d=len(h)-1;g=[]
 for k in range(d//2+1):
    g.append(h[k]-sum(t*comb(d-2*i,k-i) for i,t in enumerate(g)))
 return g

def screen(h):
 g=gamma(h)
 if len(g)<3:return False
 # A cheap floating screen only. Recheck every putative failure exactly.
 g=np.array([v/g[0] for v in g])
 z=np.roots(g[::-1])
 return any(abs(v.imag)>1e-6*max(1,abs(v.real)) for v in z)

@lru_cache(None)
def U(r,n):
 Z=[[int(i==j) if i>=j else comb(n if j==r else j,i) for i in range(r+1)] for j in range(r+1)]
 return L(range(r+1),Z)

@lru_cache(None)
def PG(r,q,aff=False):
 def gb(n,k):
    return math.prod(q**(n-i)-1 for i in range(k))//math.prod(q**(k-i)-1 for i in range(k))
 Z=[[0 if i>j else 1 if i==0 else (q**(j-i)*gb(j-1,i-1) if aff else gb(j,i)) for i in range(r+1)] for j in range(r+1)]
 return L(range(r+1),Z)
'''
Path("dchsearch.py").write_text(src)
from dchsearch import *
print("U(3,4)",U(3,4).H(),"B6",U(6,6).H())
random.seed(7601)
def block(r):
 t=random.randrange(4)
 if t<=1:
    n=r+random.choice([0,1,3,11,100,10**5])
    return U(r,n),('U',r,n)
 q=random.choice([2,3,11,101]);return PG(r,q,t==3),('AG' if t==3 else 'PG',r,q)
ct=0
for it in range(1200):
 r=random.randint(2,10); P,tag=block(r)
 for t in range(random.randint(1,4)):
    s=random.randint(1,8)
    if (s+1)*len(P.r)>380:break
    Q,tg=block(s);P=P.times(Q)
    k=random.randint(max(2,(s+r)//2),s+r)
    P=P.trunc(k);tag=(tag,tg,'trunc',k);r=k
 if r<5:continue
 h=P.H();ct+=1
 if screen(h):
    print("CANDIDATE",tag,h,gamma(h));break
else: print("No numerical hit among",ct,"random products / iterated truncations")
```

