```python
from math import comb
from fractions import Fraction
from functools import cache
import numpy as np
@cache
def ga(n,k,q):
    if k==0 or k==n:return 1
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
def solve(d,u,v,r,q): # u and v are dimensions modulo intersection
    B=[[0]*(k//2+1) for k in range(r)]
    for s in range(min(r-1,d)+1):
        for a in range(min(r-1-s,u)+1):
            for b in range(min(r-1-s-a,v)+1):
                c=ga(d,s,q)*ga(u,a,q)*ga(v,b,q)*q**((a+b)*(d-s))
                for k,x in enumerate(solve(s,a,b,s+a+b,q)[1]):
                    B[s+a+b][k]+=c*x
    return top(B),top(B,1)
def test(p):
    if len(p)==3:return 1-4*(p[0]*p[2]/p[1]**2)
    s=Fraction(p[0],p[1])
    roots=np.roots([float(c*s**j/p[0]) for j,c in reversed(list(enumerate(p)))])
    if max(abs(roots.imag))>1.e-6:return -1
    return min(abs(np.diff(np.sort(roots)))/(1+abs(np.sort(roots)[:-1])))
for r in (5,6,7,8,10,12):
    best=(2,)
    for q in (2,7,64,1024):
        for n in range(r,r+3):
            for d in range(1,n-1):
                for a in range(1,(n-d)//2+1):
                    p=solve(d,a,n-d-a,r,q)[0]
                    val=test(p)
                    if val<best[0]:best=(val,(d,a,n-d-a,r,q))
                    if val<0:
                        print('candidate',best,p);quit()
    print(best,flush=True)
```

