```python
from functools import cache
from itertools import product
from math import comb
from fractions import Fraction
import numpy as np, random
@cache
def ga(n,k,q):
    if k==0 or k==n:return 1
    if q==1:return comb(n,k)
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@cache
def W(d):
    return [(-1)**i*comb(d-i,i) for i in range(d//2+1)]
def top(B,aug=0):
    r=len(B)
    if not r:return (1,)
    p=[0]*((r-1+aug)//2+1)
    for i,a in enumerate(B):
        d=r-1-i
        for j,c in enumerate(a):
            for k,b in enumerate(W(d+aug)):p[j+k]+=(-1)**d*c*b
    return tuple(p)
def calc(ps,P=1,r=None):
    if P:ps=[p for p in ps if p[2]>1] or [(1,1,1)]
    else:ps=[p for p in ps if p[2]>0]
    rank=sum(k-P for n,q,k in ps)+P
    return C(tuple(sorted(ps)),P,rank if r is None else min(r,rank))
@cache
def opts(p,mode,r):
    n,q,k=p
    o=[]
    for j in range(mode==1,min(r,k)+1):
        a,b=(int(mode!=0),1) if j==k else (ga(n-1,j-1,q) if j else 0,ga(n,j,q))
        if mode==1:c=a
        elif mode==0:c=b-(ga(n-1,j-1,q) if 0<j<k else int(j==k))
        else:c=b
        if c:o.append((p if j==k else (j,q,j),c))
    return o
@cache
def C(ps,P,r):
    B=[[0]*(k//2+1) for k in range(r)]
    if not r:return (1,),(1,)
    for m in ((0,1) if P else (2,)):
        rows=[opts(p,m,r-1 if m!=1 else r) for p in ps]
        for choice in product(*rows):
            minor=[u for u,c in choice]
            j=sum(p[2] for p in minor)-(len(minor)-1)*(m==1)
            if j>=r:continue
            cnt=1
            for u,c in choice:cnt*=c
            for k,x in enumerate(calc(minor,int(m==1))[1]):B[j][k]+=cnt*x
    return top(B),top(B,1)
def test(p):
    if len(p)==3:return 1-4*(p[0]*p[2]/p[1]**2)
    s=Fraction(p[0],p[1])
    roots=np.roots([float(c*s**j/p[0]) for j,c in reversed(list(enumerate(p)))])
    if max(abs(roots.imag))>1.e-6:return -1
    return min(abs(np.diff(np.sort(roots)))/(1+abs(np.sort(roots)[:-1])))
random.seed(613)
for r in (5,6,7,8,9,10,12):
    best=(2,)
    for _ in range(220):
        parts=[]
        while 1+sum(k-1 for n,q,k in parts)<r:
            k=random.randrange(2,min(r,6)+1)
            q=random.choice([1,1,1,2,7,64,1024])
            n=k+random.choice([0,2,5,20,1000]) if q==1 else k+random.choice([0,0,1])
            parts.append((n,q,k))
        p=calc(parts,1,r)[0]
        val=test(p)
        if val<best[0]:best=(val,parts)
        if val<0:print("candidate",r,best,p);quit()
    print(r,best,flush=True)
```

