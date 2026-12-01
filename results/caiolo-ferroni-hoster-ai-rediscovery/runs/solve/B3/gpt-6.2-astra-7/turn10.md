```python
from math import comb,log,exp
from functools import lru_cache as memo
from itertools import accumulate
import numpy as np, random
C=memo(None)
@C
def gb(n,k,q):
    if k<0 or k>n:return 0
    p=1
    for j in range(1,min(k,n-k)+1):p=p*(q**(n+1-j)-1)//(q**j-1)
    return p
def rec(r,rows,a):
    if not r:return (1,)
    p=[0]*(r+1+a)
    for i,m,A in rows:
        s=(-1)**(r-i+1)*m
        for j,x in enumerate(A):p[j]+=s*x;p[j+r-i+a]-=s*x
    return tuple(accumulate(p[:-1]))
@C
def boo(r):return rec(r,[(i,comb(r,i),boo(i)) for i in range(r)],1)
def calc(d,h,q,A,B,k,r):
    # PG with A copies per point of a distinguished rank-h flat, B elsewhere.
    # Elongate by k, then truncate at r.
    @C
    def lower(h,b):
        return [(u,v,gb(h,u,q)*gb(b,v,q)*q**((h-u)*v))
                for u in range(h+1) for v in range(b+1) if (u,v)!=(h,b)]
    @C
    def size(h,b):return gb(h,1,q)*A+(gb(h+b,1,q)-gb(h,1,q))*B
    @C
    def span(h,b,i):
        if i<h+b or i>size(h,b):return 0
        return comb(size(h,b),i)-sum(n*span(u,v,i) for u,v,n in lower(h,b))
    @C
    def pol(h,b,r,a):
        rows=[]
        for u,v,n in lower(h,b)+[(h,b,1)]:
            j=u+v
            for i in range(j,min(r,j+k)):
                rows.append((i,n*span(u,v,i),boo(i)))
            if (u,v)!=(h,b) and j+k<r and size(u,v)>=j+k:
                rows.append((j+k,n,pol(u,v,j+k,1)))
        return rec(r,rows,a)
    return pol(h,d-h,r,0)
def gamma(a):
    d=len(a)-1;b=[]
    for i in range(d//2+1):b.append(a[i]-sum(b[j]*comb(d-2*j,i-j) for j in range(i)))
    return b
def score(g):
    if len(g)==3:return (g[1]**2-4*g[0]*g[2])/g[1]**2
    z=np.roots([exp(log(x)-log(g[0])+i*(log(g[0])-log(g[-1]))/(len(g)-1)) for i,x in reversed(list(enumerate(g)))])
    if max(abs(x.imag) for x in z)>1e-8:return -max(abs(x.imag)/abs(x) for x in z)
    a=sorted(-x.real for x in z)
    return min((v-u)/(v+u) for u,v in zip(a,a[1:]))
best={};random.seed(915)
for it in range(1800):
    d=random.randint(3,10);h=random.randint(1,d-1);q=random.choice([2,4,16,256,2**16])
    A=q**random.randint(0,d);B=random.choice([1,1,2,q,q**3]);k=random.randint(1,7)
    if d+k<5:continue
    r=random.randint(max(5,d+k-4),d+k)
    g=gamma(calc(d,h,q,A,B,k,r));s=score(g)
    if r not in best or s<best[r][0]:best[r]=(round(s,6),d,h,q,A,B,k,r)
    if s<0:print("candidate",d,h,q,A,B,k,r,g,flush=True);break
print(best)
```
