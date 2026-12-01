```python
from math import comb, log, exp
from functools import cache
import numpy as np, random, time
random.seed(7317)
@cache
def B(n,k,q):
    if k<0 or k>n:return 0
    if not k:return 1
    return B(n,k-1,q)*(q**(n-k+1)-1)//(q**k-1)
@cache
def Z(d):return tuple((-1)**i*comb(d-i,i) for i in range(1+d//2))
@cache
def core(b,u,k,t,q,Q):
    return B(u,t,q)*sum(B(u-t,h,q)*(-1)**h*q**comb(h,2)*B(b-t-h,k-t-h,Q) for h in range(min(k,u)-t+1))
@cache
def gamma(l,b,u,q,Q,r,h):
    # PG(l+u-1,q) and PG(b-1,Q) overlap along the K-span of an
    # F_q-rational u-space. A flat has rational outside projection d,
    # large-field intersection dimension k, and common rational core t.
    if r==0:return (1,)
    p=[0]*(1+(r-h)//2)
    for k in range(min(r,b+1)):
        for t in range(min(u,k)+1):
            c=core(b,u,k,t,q,Q)
            if not c:continue
            for d in range(min(r-k,l+1)):
                gap=r-k-d;m=c*B(l,d,q)*q**((u-t)*d)*(-1)**(gap+1)
                A=gamma(d,k,t,q,Q,k+d,0)
                for j,z in enumerate(Z(gap-h)):
                    for i,f in enumerate(A):p[i+j]+=m*z*f
    return tuple(p)
def score(g):
    s=(log(g[0])-log(g[-1]))/(len(g)-1)
    z=sorted(np.roots([exp(log(c)-log(g[0])+i*s) for i,c in enumerate(g)][::-1]),key=lambda v:v.real)
    if max(abs(x.imag)/abs(x) for x in z)>1e-8:return -max(abs(x.imag)/abs(x) for x in z)
    return min(abs((a-b)/(a+b)) for a,b in zip(z,z[1:]))
best=(2,);start=time.monotonic()
for it in range(5000):
    q=random.choice([2,4,16,256]);Q=q**random.choice([1,2,3,4,8,16])
    r=random.randint(5,15);b=random.randint(1,r+3);l=random.randint(max(0,r-b),r)
    u=random.randint(0,b)
    g=gamma(l,b,u,q,Q,r,1);s=score(g)
    if s<best[0]:best=s,(l,b,u,q,Q,r)
    if s<0:print("candidate",it,best,flush=True);break
    if time.monotonic()-start>160:break
print("mixed subfield geometries:",it+1,"instances; best",best)
```
