```python
from math import comb
from functools import lru_cache
import numpy as np
from itertools import product

@lru_cache(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)

# A type j of lower interval has rank R[j]. L[j][i] counts its flats of type i.
def tower(R,rows):return R,rows
def U(r,n):return list(range(r+1)),[[comb(n if i==r else i,j) for j in range(i)]+[1] for i in range(r+1)]
def PG(r,q):return list(range(r+1)),[[ga(i,j,q) for j in range(i+1)] for i in range(r+1)]
def AG(r,q):return list(range(r+1)), [[1]+[q**(i-j)*ga(i-1,j-1,q) for j in range(1,i)]+[1] if i else [1] for i in range(r+1)]
def prod(A,B,cap):
    R,L=A; S,N=B
    ij=sorted(((i,j) for i in range(len(R)) for j in range(len(S)) if R[i]+S[j]<cap),key=lambda p:R[p[0]]+S[p[1]])+[(len(R)-1,len(S)-1)]
    return [R[i]+S[j] for i,j in ij[:-1]]+[cap],[[L[i][a]*N[j][b] if a<=i and b<=j else 0 for a,b in ij[:k+1]] for k,(i,j) in enumerate(ij)]
def calc(A):
    R,L=A; fs=[]
    for j,r in enumerate(R):
        if not r: fs.append([1]);continue
        d=[0]*(r+2)
        for i,c in enumerate(L[j][:-1]):
            if c:
                gap=r-R[i]; c*=(-1)**(gap+1)
                for k,v in enumerate(fs[i]):
                    d[k]+=v*c;d[k+gap+1]-=v*c
        a=0;f=[]
        for v in d[:-1]:a+=v;f.append(a)
        fs.append(f)
    h=fs[-1].copy()
    for i,c in enumerate(L[-1][:-1]):
        gap=R[-1]-R[i];c*=(-1)**gap
        for k,v in enumerate(fs[i]):h[k+gap]+=v*c
    assert h.pop()==0 and h==h[::-1]
    return h
def gamma(h):
    a=h.copy();d=len(a)-1;g=[]
    for k in range(d//2+1):
        g.append(a[k])
        for j in range(d-2*k+1):a[k+j]-=g[-1]*comb(d-2*k,j)
    assert not any(a)
    return g
def score(g):
    if len(g)<3:return 1.
    scale=(g[0]/g[-1])**(1/(len(g)-1))
    w=np.roots([(v/g[0])*scale**k for k,v in enumerate(g)][::-1])
    if max(abs(z.imag)/(1e-100+abs(z)) for z in w)>1e-7:return -1
    a=sorted(-z.real for z in w)
    return min((v-u)/(u+v) for u,v in zip(a,a[1:]))
print('U(3,4)',calc(U(3,4)))
import random
rng=random.Random(123)
best=(2,None); n=0
for it in range(4000):
    data=[]; factors=[]
    for j in range(rng.choice([2,2,2,3])):
        r=rng.randint(2,8 if j<2 else 4);q=rng.choice([2,3,7,31,257,65537])
        kind=rng.choice(['U','U','PG','AG'])
        if kind=='U': q=rng.choice([r,r+1,2*r,5*r,50*r,10000*r])
        data.append((kind,r,q));factors.append(globals()[kind](r,q))
    A=factors[0]
    for j,B in enumerate(factors[1:]):
        m=A[0][-1]+B[0][-1]
        cap=rng.randint(min(5,m),min(17,m))
        data.append(cap);A=prod(A,B,cap)
    g=gamma(calc(A));s=score(g);n+=1
    if s<best[0]:best=s,(data,g)
    if s<0:break
print("searched",n,"best",best)
```
