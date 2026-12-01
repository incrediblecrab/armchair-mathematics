```python
from pathlib import Path
p=Path('/tmp/cfh_search.py')
p.write_text('''
from math import comb, prod
from functools import lru_cache
import itertools, numpy as np
from collections import defaultdict
import sympy as sp

class Lat:
    # Each row counts lower flats of each type, including itself
    def __init__(self,r,z):
        self.r=r; self.z=z
    def trunc(self,k):
        if k>=self.r[-1]: return self
        keep=[i for i in range(len(self.r)) if self.r[i]<k]+[len(self.r)-1]
        idx={j:i for i,j in enumerate(keep)}
        return Lat([self.r[i] for i in keep[:-1]]+[k],[{idx[j]:n for j,n in self.z[i].items() if j in idx} for i in keep])
    def __mul__(self,other):
        t=len(other.r)
        return Lat([a+b for a in self.r for b in other.r],
             [{i*t+j:a*b for i,a in row.items() for j,b in col.items()} for row in self.z for col in other.z])
    @property
    @lru_cache(None)
    def mu(self):
        mu=[]
        for i,row in enumerate(self.z):
            m=defaultdict(int); m[i]=1
            for j,a in row.items():
                if j!=i:
                    for k,b in mu[j].items(): m[k]-=a*b
            mu.append(dict(m))
        return mu
    def H(self):
        hs=[]
        for i,(r,m) in enumerate(zip(self.r,self.mu)):
            h=[abs(m.get(0,0))]+[0]*max(0,r-1)
            for s,n in m.items():
                if s==i: continue
                gap=r-self.r[s]
                for a in range(1,gap):
                    for j,v in enumerate(hs[s]): h[a+j]+=abs(n)*v
            hs.append(h)
        return hs[-1]
    def Zdual(self,mx):
        v=[int(i==0) for i in range(len(self.r))]
        Z=[v[-1]]
        for k in range(mx):
            v=[sum(abs(b)*v[s] for s,b in row.items()) for row in self.mu]; Z.append(v[-1])
        return Z
def ga(n,k,q):
    if k<0 or k>n: return 0
    if q==1: return comb(n,k)
    return prod(q**(n-i)-1 for i in range(k))//prod(q**(k-i)-1 for i in range(k))
def PG(d,q): return Lat(list(range(d+1)),[{j:ga(i,j,q) for j in range(i+1)} for i in range(d+1)])
def U(r,n): return PG(n,1).trunc(r) if n<100 else Lat(list(range(r+1)),[{j:comb(i,j) for j in range(i+1)} for i in range(r)]+[{j:comb(n,j) for j in range(r)}|{r:1}])
def gamma(h):
    g=[]; d=len(h)-1
    for i in range(d//2+1):
        g.append(h[i]-sum(c*comb(d-2*j,i-j) for j,c in enumerate(g)))
    return g
def rr(g, exact=False):
    while len(g)>1 and not g[-1]:g=g[:-1]
    if len(g)<3: return True
    if len(g)==3:return g[1]**2>=4*g[2]*g[0]
    if exact:
        p=sp.Poly.from_list(g[::-1],sp.Symbol('x')).sqf_part()
        return p.count_roots(-sp.oo,0)==p.degree()
    from math import log,exp
    scale=(log(g[0])-log(g[-1]))/(len(g)-1)
    co=[exp(log(x)-log(g[0])+i*scale) if x>0 else 0 for i,x in enumerate(g)]
    return max(abs(z.imag)/(1+abs(z.real)) for z in np.roots(co[::-1]))<1e-6
''')
import sys
sys.path.insert(0,'/tmp')
from cfh_search import *
for A in [PG(4,2),U(3,4),U(6,12), (PG(4,10)*PG(6,1)).trunc(7)]:
    h=A.H()
    print(h,gamma(h),rr(gamma(h)))
```

