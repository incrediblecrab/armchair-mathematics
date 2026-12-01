```python
from math import comb,prod
from functools import lru_cache as cache
from itertools import product
from collections import Counter
import numpy as np, random, time

# Flat orbits: key = (restriction type, simplified contraction type).
Z=('B',0)
def B(r):return ('B',r)
def U(r,n):
    if r<=1 or r==n:return B(r)
    return ('U',r,n)
def P(r,q):return B(r) if r<=1 else ('P',r,q)
def join(*ms):
    parts=[]; b=0
    for m in ms:parts.extend(m[2] if m[0]=='D' else (m,))
    other=[]
    for p in parts:
        if p[0]=='B': b+=p[1]
        else:other.append(p)
    if b:other.append(B(b))
    if not other:return Z
    if len(other)==1:return other[0]
    return ('D',sum(p[1] for p in other),tuple(sorted(other)))
def trunc(m,k):
    if k==m[1]:return m
    if k<=1:return B(k)
    if m[0] in ('B','U'):return U(k,m[-1])
    if m[0]=='T':return trunc(m[2],k)
    return ('T',k,m)
def cone(m,q):
    if not m[1]:return B(1)
    if m[1]==1 or m==P(m[1],q): return P(m[1]+1,q)
    return ('C',m[1]+1,m,q)
@cache(None)
def gauss(n,k,q):
    if k==0 or k==n:return 1
    return gauss(n-1,k-1,q)+q**k*gauss(n-1,k,q)
@cache(None)
def flats(m):
    t,r=m[:2]
    if not r:return ((Z,Z,1),)
    out=Counter()
    def put(l,h,v):out[l,h]+=v
    put(Z,m,1); put(m,Z,1)
    if t in ('B','U','P'):
        n=m[-1]
        for j in range(1,r):
            if t=='P':put(P(j,n),P(r-j,n),gauss(r,j,n))
            else:put(B(j),U(r-j,n-j),comb(n,j))
    elif t=='D':
        a=m[2][0]; b=join(*m[2][1:])
        for l,h,v in flats(a):
            for ll,hh,w in flats(b):
                if 0<l[1]+ll[1]<r:put(join(l,ll),join(h,hh),v*w)
    elif t=='T':
        for l,h,v in flats(m[2]):
            if 0<l[1]<r:put(l,trunc(h,r-l[1]),v)
    elif t=='C':
        b,q=m[2:]
        for l,h,v in flats(b):
            if l[1]:put(l,cone(h,q),q**l[1]*v)
            if h[1]:put(cone(l,q),h,v)
    return tuple((l,h,c) for (l,h),c in out.items())
@cache(None)
def mu(m):
    t,r=m[:2]
    if t=='B':return 1
    if t=='U':return comb(m[2]-1,r-1)
    if t=='P':return m[2]**comb(r,2)
    if t=='D':return prod(map(mu,m[2]))
    if t=='C':return mu(m[2])*m[3]**(r-1)
    return sum(c*mu(l)*(-1)**(r-l[1]-1) for l,h,c in flats(m) if h[1])
@cache(None)
def H(m):
    r=m[1]
    if r<=1:return (1,)
    a=[mu(m)]+[0]*(r-1)
    for l,h,c in flats(m):
        k=h[1]
        if k<2:continue
        v=mu(h)*c
        for i,x in enumerate(H(l)):
            for j in range(1,k):a[i+j]+=x*v
    return tuple(a)
def gamma(h):
    a=list(h); d=len(h)-1; g=[]
    for i in range(d//2+1):
        g.append(a[i])
        for j in range(d-2*i+1): a[i+j]-=g[-1]*comb(d-2*i,j)
    assert not any(a)
    return tuple(g)
def gap(g):
    if len(g)<3:return 1e6
    from math import log,exp
    s=(log(g[0])-log(g[-1]))/(len(g)-1)
    z=np.roots([exp(log(c)-log(g[0])+i*s) for i,c in reversed(list(enumerate(g)))])
    if max(abs(z.imag)/abs(z))>1e-5:return -1
    z=sorted(z.real);return min(a/b-1 for a,b in zip(z,z[1:]))
rng=random.Random(2221)
def build(R):
    if R<=1:return B(R)
    op=rng.randrange(9)
    if op==0:return U(R,R+rng.choice([1,4,50,10000]))
    if op==1:return P(R,rng.choice([2,4,16,256]))
    if op<=4:return cone(build(R-1),rng.choice([2,4,16,256,2**20]))
    if op<=6:
        k=rng.randrange(1,R);return join(build(k),build(R-k))
    k=rng.randrange(1,R);return trunc(join(build(R-k),U(k+1,k+rng.choice([2,7,60,1000]))),R)
best=1e6; start=time.monotonic()
for it in range(4000):
    m=build(rng.randrange(5,12))
    h=H(m);g=gamma(h);v=gap(g)
    if v<best:best,rec=v,(m,g)
    if v<0 or time.monotonic()-start>70:break
    if it%100==99:
        for f in (flats,mu,H):f.cache_clear()
print('tested',it+1,'best',best,'example',rec)
```

