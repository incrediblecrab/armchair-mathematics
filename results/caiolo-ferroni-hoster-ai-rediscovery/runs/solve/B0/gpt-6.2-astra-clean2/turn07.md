```python
from functools import lru_cache as C
from math import comb
import random,time,numpy as np,sympy as sp
@C(None)
def Q(n,k,q):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
@C(None)
def V(d,s):
    return [(-1)**(d-1+i)*comb(d-s-i,i) for i in range((d-s)//2+1)]
def calc(r,terms):
    if r==0:return (1,),(1,)
    A=[[0]*(k//2+1) for k in range(r)]
    for k,c,p in terms:
        for j,h in enumerate(p):A[k][j]+=c*h
    out=[]
    for s in (1,0):
        g=[0]*((r-s)//2+1)
        for k,a in enumerate(A):
            for i,v in enumerate(V(r-k,s)):
                for j,u in enumerate(a):g[i+j]+=u*v
        out.append(tuple(g))
    return tuple(out)
@C(None)
def pgprod(a,q,b,t):
    return calc(a+b,((i+j,Q(a,i,q)*Q(b,j,t),pgprod(i,q,j,t)[1])
                     for i in range(a+1) for j in range(b+1) if i+j<a+b))
# Over a transcendental extension put PG(b-1,t) generically in a k-flat of PG(r-1,q).
# b can exceed k (rank-k projection). t=1 is b independent points before projection.
@C(None)
def ext(r,q,k,b,t):
    if k==0 or b==0:return pgprod(r,q,0,1)
    def terms():
        for i in range(r+1):
            for h in range(max(0,i+k-r),min(i,k)+1):
                c=Q(k,h,q)*Q(r-k,i-h,q)*q**((k-h)*(i-h))
                if h==k:
                    if i<r:yield i,c,ext(i,q,k,b,t)[1]
                else:
                    for j in range(min(b,k-h-1)+1):
                        yield i+j,c*Q(b,j,t),pgprod(i,q,j,t)[1]
    return calc(r,terms())
def check(g):
    if len(g)==3:return float((g[1]**2-4*g[0]*g[2])/g[1]**2)
    roots=np.roots([float(v/g[0]) for v in reversed(g)])
    if max(abs(z.imag)/max(abs(z),1e-100) for z in roots)>1e-5:
        f=sp.Poly.from_list(list(g[::-1]),sp.Symbol('x'))
        if sum(k for _,k in f.intervals())<f.degree():return -1
    roots=sorted(abs(i) for i in roots)
    return min((a-b)/(a+b) for a,b in zip(roots[1:],roots))
random.seed(14)
start=time.monotonic();i=0;worst=(1,None)
while i<40000 and time.monotonic()-start<200:
    r=random.randrange(5,13);k=random.randrange(2,r+1)
    q=random.choice([1,2,4,16,256,2**16])
    t=random.choice([1,1,1,2,4,16,256,2**16])
    b=random.choice([*range(2,15),20,50] if t>1 else [*range(2,14),60,1000,65536,2**36])
    args=r,q,k,b,t
    g=ext(*args)[0];v=check(g)
    if v<worst[0]:worst=v,(args,g)
    if v<0:break
    i+=1
    if i%1000==0:ext.cache_clear();Q.cache_clear()
print(i,worst)
```
