```python
from math import comb, exp, log
from functools import lru_cache
from collections import Counter
import itertools, random, time
import numpy as np
import sympy as sp

C=lru_cache(None)
def B(r):return ('B',r,r)
def atom(kind,r,n,*args):
    return B(r) if n==r else (kind,r,n,*args)
def P(r,q):return atom('P',r,(q**r-1)//(q-1),q)
def A(r,q):return B(0) if not r else atom('A',r,q**(r-1),q)
def U(r,n):return atom('U',r,n)
def dim(m):return m[1]
def size(m):return m[2]
def D(a,b):
    if not dim(a):return b
    if not dim(b):return a
    if a>b:return D(b,a)
    return atom('D',dim(a)+dim(b),size(a)+size(b),a,b)
def T(m,r):
    if dim(m)==r:return m
    if m[0]=='T':return T(m[3],r)
    if m[0] in ('B','U'):return U(r,size(m))
    return atom('T',r,size(m),m)
def L(m,k):
    if k==0:return m
    r=min(size(m),dim(m)+k)
    if m[0] in ('B','U'):return U(r,size(m))
    if m[0]=='L':return L(m[3],k+m[4])
    return atom('L',r,size(m),m,k)
@C
def gb(n,k,q):
    return 1 if k==0 or k==n else gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

# Inventory of restrictions to rank-i flats, with multiplicities.
@C
def layer(m,i):
    g,r,n=m[:3]
    if i==0:return ((B(0),1),)
    if i==r:return ((m,1),)
    if g=='B' or g=='U':return ((B(i),comb(n,i)),)
    if g=='P':return ((P(i,m[3]),gb(r,i,m[3])),)
    if g=='A':
        q=m[3];return ((A(i,q),q**(r-i)*gb(r-1,i-1,q)),)
    if g=='T':return layer(m[3],i)
    u=Counter()
    if g=='D':
        a,b=m[3:]
        for j in range(max(0,i-dim(b)),min(dim(a),i)+1):
            for l,z in layer(a,j):
                for v,t in layer(b,i-j):u[D(l,v)]+=z*t
    if g=='L':
        a,k=m[3:]
        if i>=k:
            for F,z in layer(a,i-k):
                if size(F)-dim(F)>=k:u[L(F,k)]+=z
        u[B(i)]+=sum(z*span(F,i) for j in range(max(0,i-k+1),min(dim(a),i)+1)
                     for F,z in layer(a,j) if size(F)>=i)
    return tuple((F,z) for F,z in u.items() if z)
@C
def span(m,j):
    if size(m)<j or dim(m)>j:return 0
    return comb(size(m),j)-sum(z*span(F,j) for i in range(dim(m))
                               for F,z in layer(m,i) if size(F)>=j)
@C
def FandH(m):
    r=dim(m)
    if not r:return (1,),(1,)
    acc=[0]*(r+2);end=[0]*(r+1)
    for i in range(r):
        d=r-i;c=(-1)**(d-1)
        for a,z in layer(m,i):
            for j,v in enumerate(FandH(a)[0]):
                e=c*z*v;acc[j]+=e;acc[j+d+1]-=e;end[j+d]+=e
    for j in range(1,r+1):acc[j]+=acc[j-1]
    f=tuple(acc[:-1]);h=tuple(x-z for x,z in zip(f,end))
    assert h[-1]==0 and f==f[::-1] and h[:-1]==h[-2::-1]
    return f,h[:-1]
def score(h):
    d=len(h)-1;g=[]
    for j in range(d//2+1):
        g.append(h[j]-sum(v*comb(d-2*i,j-i) for i,v in enumerate(g)))
    k=len(g)-1
    if k==2:return (g[1]**2-4*g[0]*g[2])/g[1]**2
    scale=(log(g[0])-log(g[-1]))/k
    u=sorted(-z.real*exp(scale) for z in np.roots([
        exp(log(v)-log(g[0])+i*scale) for i,v in reversed(list(enumerate(g)))]))
    if min(u)>0 and all((-1)**j*sum(c*(-m)**i*n**(k-i) for i,c in enumerate(g))>0
                    for j,(a,b) in enumerate(zip(u,u[1:]),1)
                    for m,n in [((a*b)**.5).as_integer_ratio()]):
        return min((b-a)/(a+b) for a,b in zip(u,u[1:]))
    if sum(m for _,m in sp.Poly.from_list(g[::-1],sp.Symbol('x')).intervals())<k:return -1
    return 0
rng=random.Random(631);start=time.monotonic();best=(2,None);count=0
def base(r):
    q=rng.choice([2,4,31,257,2**24])
    return rng.choice([P(r,q),A(r,q),U(r,rng.choice([r+2,100,10**8]))])
for it in range(50000):
    m=base(rng.randint(2,7))
    for j in range(rng.randint(1,6)):
        op=rng.randrange(5)
        if op<=1:m=L(m,rng.randint(1,4))
        elif op==2:m=D(m,base(rng.randint(1,4)))
        elif op==3:m=D(m,B(1))
        else:m=T(m,rng.randint(2,dim(m)))
        if dim(m)>13:m=T(m,rng.randint(5,11))
    if dim(m)>=5:
        h=FandH(m)[1];s=score(h);count+=1
        if s<best[0]:best=s,m
        if s<0:print("FOUND",m,h,flush=True);break
    if it%40==0:
        layer.cache_clear();span.cache_clear();FandH.cache_clear()
        if time.monotonic()-start>210:break
print("Certified real:",count,"closest:",best)
```
