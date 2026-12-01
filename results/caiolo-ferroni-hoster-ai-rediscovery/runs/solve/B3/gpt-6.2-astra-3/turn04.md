```python
from math import comb
from functools import cache
import numpy as np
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
    if r==0:return (1,)
    p=[0]*((r-1+aug)//2+1)
    for i,a in enumerate(B):
        d=r-1-i
        for j,c in enumerate(a):
            for k,b in enumerate(W(d+aug)):
                p[j+k]+=(-1)**d*c*b
    return tuple(p)
@cache
def aug(i,j,q,s):
    if i+j==0:return (1,)
    B=[[0]*(k//2+1) for k in range(i+j)]
    for a in range(i+1):
        for b in range(min(j,i+j-1-a)+1):
            c=ga(i,a,q)*ga(j,b,s)
            for k,v in enumerate(aug(a,b,q,s)):B[a+b][k]+=c*v
    return top(B,1)
def test(p):
    if len(p)==3:return 1-4*(p[0]*p[2]/p[1]**2)
    if len(p)==1:return 1
    from fractions import Fraction
    s=Fraction(p[0],p[1])
    roots=np.roots([float(c*s**j/p[0]) for j,c in reversed(list(enumerate(p)))])
    if max(abs(roots.imag))>1.e-6:return -1
    return min(abs(np.diff(np.sort(roots)))/(1+abs(np.sort(roots)[:-1])))
def trunc(n,m,q,s,r):
    B=[[0]*(i//2+1) for i in range(r)]
    for i in range(min(n,r-1)+1):
        for j in range(min(m,r-1-i)+1):
            c=ga(n,i,q)*ga(m,j,s)
            for k,v in enumerate(aug(i,j,q,s)):B[i+j][k]+=c*v
    return top(B)
for r in [5,6,7,8,10,12,16]:
    best=(2,)
    for q in (2,7,64,1024):
        for n in range(r-2,r+2):
            for s in (1,2,q):
                ms=([1,2,3]+[max(1,int(c*q**a)) for a in (0.5,1,1.5,2,2.5,3,4,5) for c in (.25,1,4)]) if s==1 else range(1,2*r+1)
                for m in set(ms):
                    if m+n<r:continue
                    p=trunc(n,m,q,s,r)
                    val=test(p)
                    if val<best[0]:best=(val,(n,m,q,s,r))
                    if val<0:
                        print('candidate',best,p);quit()
    print(best,flush=True)
```

