```python
from math import comb,factorial,log,exp,prod
from functools import cache
from collections import Counter
import numpy as np,time,random
random.seed(7312)
# Dowling lattices, including restrictions deleting an arbitrary subset of
# coordinate points. A zero block of size one is allowed only at a retained joint.
@cache
def parts(n):
    if not n:return ((),)
    return tuple((i,)+p for i in range(1,n+1) for p in parts(n-i) if not p or i<=p[0])
@cache
def partcount(p):
    return factorial(sum(p))//prod(factorial(i) for i in p)//prod(factorial(m) for m in Counter(p).values())
@cache
def Z(d):return tuple((-1)**i*comb(d-i,i) for i in range(1+d//2))
def calc(r,c,h):
    if not r:return (1,)
    p=[0]*(1+(r-h)//2)
    for (a,b,bs),n in c.items():
        d=r-a-sum(i-1 for i in bs)
        if not d:continue
        for j,z in enumerate(Z(d-h)):
            m=n*(-1)**(d+1)*z
            for k,f in enumerate(gamma(a,b,bs,Q,r-d,0)):p[j+k]+=m*f
    return tuple(p)
@cache
def gamma(n,b,bs,q,r,h):
    c=Counter()
    for a in range(min(n,r-1)+1):
        for k in range(max(0,b+a-n),min(a,b)+1):
            if a==1 and k==0:continue
            for p in parts(n-a):
                s=n-a-len(p)
                if s+a<r:
                    c[a,k,tuple(i for i in p if i>1)]+=comb(b,k)*comb(n-b,a-k)*partcount(p)*q**s
    if not r:return (1,)
    for B in bs:
        t=Counter()
        for p in parts(B):
            J=tuple(i for i in p if i>1)
            for (a,k,ss),v in c.items():
                if a+sum(i-1 for i in J+ss)<r:t[a,k,tuple(sorted(ss+J))]+=v*partcount(p)
        c=t
    return calc(r,c,h)
def score(g):
    if len(g)<3:return 1.
    s=(log(g[0])-log(g[-1]))/(len(g)-1)
    z=sorted(np.roots([exp(log(c)-log(g[0])+i*s) for i,c in enumerate(g)][::-1]),key=lambda v:v.real)
    if max(abs(x.imag)/abs(x) for x in z)>1e-8:return -max(abs(x.imag)/abs(x) for x in z)
    return min(abs((a-b)/(a+b)) for a,b in zip(z,z[1:]))
best=(2,);start=time.monotonic()
for it in range(1200):
    Q=random.choice([2,4,16,256,2**20]);n=random.randint(5,15)
    b=random.randint(0,n);bs=random.choice([(),(),(3,),(2,2)])
    r=random.randint(5,min(n+sum(x-1 for x in bs),14))
    g=gamma(n,b,bs,Q,r,1);s=score(g)
    if s<best[0]:best=s,(n,b,bs,Q,r)
    if s<0:print("candidate",it,best,g,flush=True);break
    if time.monotonic()-start>160:break
print("joint-deleted Dowling lattices:",it+1,"instances; best",best)
```
