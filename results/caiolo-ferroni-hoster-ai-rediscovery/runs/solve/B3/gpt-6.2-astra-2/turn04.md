```python
from functools import lru_cache as memo
from itertools import product
from math import comb, log
import numpy as np
@memo(None)
def gaussian(n,q):
    if n==0:return (1,)
    p=gaussian(n-1,q)
    return (1,)+tuple(p[i-1]+q**i*p[i] for i in range(1,n))+(1,)
@memo(None)
def counts(t,k):
    kind,q=t
    if kind=='p':return gaussian(k,q)
    if kind=='a':return (1,)+tuple(q**(k-j)*gaussian(k-1,q)[j-1] for j in range(1,k+1))
    return tuple(comb(k+q,i) for i in range(k))+(1,)
@memo(None)
def br(d):
    return [(-1)**i*comb(d-i,i) for i in range(d//2+1)]
@memo(None)
def poly(sp,r):
    if r==0:return (1,),(1,)
    f=[0]*(r//2+1);h=[0]*((r-1)//2+1)
    for js in product(*(range(min(k,r-1)+1) for t,k in sp)):
        j=sum(js)
        if j>=r:continue
        d=r-j;w=(-1)**(d+1);ls=[]
        for (t,k),i in zip(sp,js):
            w*=counts(t,k)[i]
            if i:ls.append((('p',1) if t[0]=='u' and i<k else t,i))
        g=poly(tuple(sorted(ls)),j)[0]
        for a,b in enumerate(g):
            v=w*b
            for z,c in enumerate(br(d)):f[a+z]+=v*c
            for z,c in enumerate(br(d-1)):h[a+z]+=v*c
    return tuple(f),tuple(h)
def score(h):
    if len(h)<3:return 1e5
    k=len(h)-1;s=(log(h[0])-log(h[-1]))/k
    v=[np.exp(log(c)-log(h[0])+i*s) for i,c in enumerate(h)]
    roots=np.roots(v[::-1])
    if max(abs(roots.imag)/(1e-12+abs(roots)))>1e-6:return -1
    a=sorted(np.log(abs(roots)))
    return min(np.diff(a))
best={}
for r in range(5,12):
    for a in range(2,r+1):
        for b in sorted({r-a,r-a+1,r-2,r,r+3}-{0,1}):
            for t1,t2 in product([('p',2),('p',7),('p',101),('a',3)], [('p',1),('p',3),('p',101),('u',30),('u',3000)]):
                sp=tuple(sorted(((t1,a),(t2,b))))
                h=poly(sp,r)[1]
                s=score(h)
                if r not in best or s<best[r][0]:best[r]=(s,sp,h)
                if s<0:print('candidate',r,sp,h);raise SystemExit
print([(r,round(s,6),sp) for r,(s,sp,h) in best.items()])
```

