```python
from math import comb, log, exp
from functools import lru_cache as C
import numpy as np, random, time
@C(None)
def Q(d,j,q):
    if j<0 or j>d:return 0
    if j==0 or j==d:return 1
    return Q(d-1,j-1,q)+q**j*Q(d-1,j,q)
# Type P(projective q-point space), U(uniform), B(Boolean)
def B(r):return ('B',r,r)
def N(t,r,n):return (t,r,n)
def pts(p):
    t,r,n=p
    return (n**r-1)//(n-1) if t=='P' else n
@C(None)
def levels(p):
    t,r,n=p
    if t=='P':return tuple((Q(r,i,n),N(t,i,n)) for i in range(r+1))
    return tuple((comb(n,i),B(i)) for i in range(r))+((1,p),)
@C(None)
def span(p,s):
    if s<p[1] or s>pts(p):return 0
    return comb(pts(p),s)-sum(c*span(l,s) for c,l in levels(p)[:-1])
# F* recursion with an extra Boolean direct summand, restricted to first R ranks
@C(None)
def calc(a,b,extra,R,free=True):
    if R==0:return (1,), (1,)
    m=a[1]; n=b[1]; A=[0]*(R+1); D=[0]*R
    def add(i,c,f):
        e=R-i; z=c*(-1)**e
        for u,v in enumerate(f):
            v*=z
            if u+e<R:D[u+e]+=v
            for j in range(e+1):A[u+j]-=v
    for j in range(min(extra,R-1)+1):
        z=comb(extra,j)
        for i,(c,l) in enumerate(levels(a)):
            if i+j>=R:break
            if i==m or not free:
                for k,(d,h) in enumerate(levels(b)):
                    if i+j+k>=R:break
                    add(i+j+k,c*d*z,calc(l,h,j,i+j+k,free)[0])
            else:
                for s in range(min(pts(b),R-i-j-1)+1):
                    d=sum(cc*span(h,s) for k,(cc,h) in enumerate(levels(b)) if s-k<m-i)
                    if d:add(s+i+j,d*c*z,calc(l,B(0),j+s,s+i+j,False)[0])
    h=tuple(u+v for u,v in zip(A,D))
    assert h==h[::-1]
    return tuple(A),h
def gamma(h):
    a=list(h); d=len(h)-1; g=[]
    for i in range(d//2+1):
        g.append(a[i])
        for j in range(d-2*i+1): a[i+j]-=g[-1]*comb(d-2*i,j)
    assert not any(a)
    return tuple(g)
def gap(g):
    s=(log(g[0])-log(g[-1]))/(len(g)-1)
    z=np.roots([exp(log(c)-log(g[0])+i*s) for i,c in reversed(list(enumerate(g)))])
    if max(abs(z.imag)/abs(z))>1.e-6:return -1
    z.sort();return min(z[:-1]/z[1:]-1)
rng=random.Random(568)
def pick():
    r=rng.randint(1,8)
    if rng.randrange(3):return N('P',r,rng.choice([2,4,32,1024,2**20]))
    return N('U',r,r+rng.choice([0,5,50,500,50000]))
best=1e6;t=time.monotonic()
for it in range(5000):
    a=pick();b=pick()
    if a[1]+b[1]<5:continue
    R=rng.randint(5,a[1]+b[1])
    h=calc(a,b,0,R)[1];g=gamma(h);v=gap(g)
    if v<best:best,rec=v,(a,b,R,g)
    if v<0 or time.monotonic()-t>90:break
print(it+1,best,rec)
```
