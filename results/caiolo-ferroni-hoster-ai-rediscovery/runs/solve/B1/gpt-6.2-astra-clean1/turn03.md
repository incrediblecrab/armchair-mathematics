```python
from math import comb,prod
from functools import lru_cache
import numpy as np
class Lat:
 def __init__(self,r,z):self.r=r;self.z=z
 def trunc(self,k):
    if k>=self.r[-1]:return self
    I=[i for i,a in enumerate(self.r) if a<k]+[len(self.r)-1]
    return Lat([self.r[i] for i in I[:-1]]+[k], [{j:self.z[i][s] for j,s in enumerate(I) if s in self.z[i]} for i in I])
 def __mul__(self,B):
    t=len(B.r)
    return Lat([a+b for a in self.r for b in B.r],[{i*t+j:a*b for i,a in v.items() for j,b in w.items()} for v in self.z for w in B.z])
 @property
 @lru_cache(None)
 def mu(self):
    u=[]
    for i,v in enumerate(self.z):
        w={i:1}
        for j,c in v.items():
            if j!=i:
                for s,b in u[j].items():w[s]=w.get(s,0)-c*b
        u.append(w)
    return u
 def H(self):
    h=[]
    for i,(r,v) in enumerate(zip(self.r,self.mu)):
        a=[abs(v.get(0,0))]+[0]*max(0,r-1)
        for s,b in v.items():
            for j in range(1,r-self.r[s]):
                for k,c in enumerate(h[s]):a[j+k]+=abs(b)*c
        h.append(a)
    return h[-1]
 def Z(self,n):
    a=[int(i==0) for i in range(len(self.r))];z=[]
    for _ in range(n):
        a=[sum(abs(b)*a[s] for s,b in v.items()) for v in self.mu];z.append(a[-1])
    return z
def ga(n,k,q):return comb(n,k) if q==1 else prod(q**(n-i)-1 for i in range(k))//prod(q**(i+1)-1 for i in range(k))
def PG(d,q):return Lat(list(range(d+1)),[{j:ga(i,j,q) for j in range(i+1)} for i in range(d+1)])
def U(r,n):return Lat(list(range(r+1)),[{j:comb(i,j) for j in range(i+1)} for i in range(r)]+[{j:comb(n,j) for j in range(r)}|{r:1}])
def affine(q,m):
    n=q**4
    L=q**3*(q+1)*(q*q+1); P=q*q*(q*q+1)*(q*q+q+1); B=m*q*q*(q*q+1)
    return Lat([0,1,2,2,3,3,3,4],[{0:1},{0:1,1:1},{0:1,1:q,2:1},{0:1,1:2,3:1},{0:1,1:q*q,2:q*q+q,4:1},{0:1,1:q*q+1,2:q*q+q,3:q*q,5:1},{0:1,1:3,3:3,6:1},{0:1,1:n+m,2:L,3:n*m+comb(m,2),4:P-B,5:B,6:n*comb(m,2)+comb(m,3),7:1}])
def gamma(h):
 g=[]; d=len(h)-1
 for i in range(d//2+1):g.append(h[i]-sum(c*comb(d-2*j,i-j) for j,c in enumerate(g)))
 return g
def check(h):
 g=gamma(h); scale=(g[0]/g[-1])**(1/(len(g)-1))
 return np.round(np.roots([(a/g[0])*scale**i for i,a in enumerate(g)][::-1]),4)
for q in [3,31,97,1021]:
 A=affine(q,(q*q+1)//2)
 D=A.Z(8)
 print(q,'Z ratios', [round(D[i]**2/(D[i-1]*D[i+1]),3) for i in range(1,6)])
 for k in (6,7,8):
    print(k,check((A*A).trunc(k).H()))
for q in [3,13,127,1021]:
 N=q**3
 h=(PG(6,q)*U(7,N)).trunc(7).H()
 h=[x-q**6*comb(N,4)*y for x,y in zip(h,(PG(3,q)*PG(4,1)).H())]
 print('projective',q,check(h),[round(v/h[0],3) for v in gamma(h)])
```

