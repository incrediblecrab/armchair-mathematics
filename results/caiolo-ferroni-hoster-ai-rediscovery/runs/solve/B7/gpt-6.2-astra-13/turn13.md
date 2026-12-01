```python
from math import comb,log,exp
from functools import cache
import numpy as np, random
random.seed(7313)
@cache
def B(n,k,q):
    if k==0 or k==n:return 1
    return B(n-1,k-1,q)+q**k*B(n-1,k,q)
@cache
def Z(d):return tuple((-1)**i*comb(d-i,i) for i in range(1+d//2))
@cache
def PG(n,r,q,h):
    if not r:return (1,)
    p=[0]*(1+(r-h)//2)
    for i in range(r):
        for j,z in enumerate(Z(r-i-h)):
            m=(-1)**(r-i+1)*B(n,i,q)*z
            for k,f in enumerate(PG(i,i,q,0)):p[k+j]+=m*f
    return tuple(p)
def score(g):
    if len(g)<3:return 1.
    if min(g)<=0:return -2.
    s=(log(g[0])-log(g[-1]))/(len(g)-1)
    z=sorted(np.roots([exp(log(c)-log(g[0])+i*s) for i,c in enumerate(g)][::-1]),key=lambda v:v.real)
    if max(abs(x.imag)/abs(x) for x in z)>1e-8:return -max(abs(x.imag)/abs(x) for x in z)
    return min(abs((a-b)/(a+b)) for a,b in zip(z,z[1:]))
best=(2,)
for it in range(3500):
    r=random.randint(5,17);n=random.randint(r+1,2*r+1);q=random.choice([2,4,8,64,256,2**16])
    m=random.randint(r,n-1)
    C=B(n,r-1,q)//B(m,r-1,q)
    count=random.choice([1,C,max(1,C//2),max(1,C//q)])
    g=[x+count*(a-B(m,r-1,q)*b) for x,a,b in zip(PG(n,r,q,1),PG(m,r-1,q,0),PG(r-1,r-1,q,0))]
    s=score(g)
    if s<best[0]:best=s,(n,r,m,q,count)
    if s<0:print("packing candidate",r,n,m,q, "fraction",count==C, "score",s);break
print("minimum root separation",best[0],"ranks, q",best[1][:4])
```

