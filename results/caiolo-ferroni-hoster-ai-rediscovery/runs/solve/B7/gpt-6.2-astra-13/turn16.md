```python
from math import comb, log, exp
from functools import cache
import numpy as np, random, time
random.seed(7316)
@cache
def B(n,k,q):
    if k<0 or k>n:return 0
    if not k:return 1
    return B(n,k-1,q)*(q**(n-k+1)-1)//(q**k-1)
@cache
def Z(d):return tuple((-1)**i*comb(d-i,i) for i in range(1+d//2))
def calc(r,terms,h):
    if not r:return (1,)
    p=[0]*(1+(r-h)//2)
    for i,c,A in terms:
        for j,z in enumerate(Z(r-i-h)):
            m=(-1)**(r-i+1)*c*z
            for k,f in enumerate(A):p[k+j]+=m*f
    return tuple(p)
@cache
def base(n,s,q):
    return calc(n+s,((i+j,B(n,i,q)*comb(s,j),base(i,j,q)) for i in range(n+1) for j in range(s+1) if i+j<n+s),0)
@cache
def G(n,b,q,v,r,h):
    # PG(n-1,q), plus v generic points placed in a distinguished rational
    # b-dimensional vector subspace, truncated at r. Take b>=2.
    def terms():
        for i in range(r):
            for j in range(max(0,i+b-n),min(i,b)+1):
                m=B(b,j,q)*B(n-b,i-j,q)*q**((b-j)*(i-j))
                if j==b:
                    yield i,m,G(i,b,q,v,i,0)
                else:
                    for s in range(min(r-i,b-j,v+1)):
                        yield i+s,m*comb(v,s),base(i,s,q)
    return calc(r,terms(),h)
def score(g):
    if min(g)<=0:return -2.
    s=(log(g[0])-log(g[-1]))/(len(g)-1)
    z=sorted(np.roots([exp(log(c)-log(g[0])+i*s) for i,c in enumerate(g)][::-1]),key=lambda v:v.real)
    if max(abs(x.imag)/abs(x) for x in z)>1e-8:return -max(abs(x.imag)/abs(x) for x in z)
    return min(abs((a-b)/(a+b)) for a,b in zip(z,z[1:]))
best=(2,);start=time.monotonic()
for it in range(5000):
    r=random.randint(5,14);n=random.randint(r,r+5);b=random.randint(2,n)
    q=random.choice([2,4,8,64,256,2**20]);v=random.choice([1,4,15,q**random.randrange(1,n+1)*random.choice([1,3,7])])
    g=G(n,b,q,v,r,1);s=score(g)
    if s<best[0]:best=s,(n,b,q,v,r)
    if s<0:print("candidate",it,best,flush=True);break
    if time.monotonic()-start>160:break
print("principal extensions of PG:",it+1,"instances; best",best)
```
