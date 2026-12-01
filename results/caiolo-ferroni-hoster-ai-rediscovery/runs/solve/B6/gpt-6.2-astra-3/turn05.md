```python
from math import comb, prod
from functools import lru_cache as memo
from itertools import product
import random,time,numpy as np
@memo(None)
def G(n,k,q):
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
def P(r,q):return ('p',r,q if r>=2 else 1)
def U(r,n):return ('u',r,n) if 1<r<n else P(r,1)
Z=P(0,1)
def C(k,q,c):
    if not k:return c
    if not c[1] or c==P(1,1) or c==P(c[1],q):return P(k+c[1],q)
    return ('c',k+c[1],(k,q,c))
def T(r,ch):
    ch=tuple(sorted(c for c in ch if c[1]))
    if not ch:return Z
    if r==1:return P(1,1)
    if len(ch)==1 and r==ch[0][1]:return ch[0]
    return ('t',r,ch)
@memo(None)
def layers(c):
    t,r,a=c
    if t=='p':return tuple((P(j,a),G(r,j,a)) for j in range(r+1))
    if t=='u':return tuple((P(j,1),comb(a,j)) for j in range(r))+((c,1),)
    out={}
    if t=='c':
        k,q,s=a
        for j in range(k+1):
            for d,m in layers(s):
                z=C(j,q,d)
                out[z]=out.get(z,0)+G(k,j,q)*q**((k-j)*d[1])*m
    else:
        for v in product(*(layers(s) for s in a)):
            j=sum(p[0][1] for p in v)
            if j<r:
                z=T(j,[p[0] for p in v])
                out[z]=out.get(z,0)+prod(p[1] for p in v)
        out[c]=1
    return tuple(out.items())
@memo(None)
def F(c):
    return calc(c,c[1],1) if c[1] else (1,)
def calc(c,r,aug):
    a=[0]*(r+aug+1)
    for k,m in layers(c):
        d=r-k[1]
        if d<=0:continue
        t=m*(-1)**(d+1)
        for i,v in enumerate(F(k)):
            a[i]+=t*v; a[i+d+aug]-=t*v
    for i in range(1,len(a)):a[i]+=a[i-1]
    return a[:-1]
def gam(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(v*comb(d-2*j,i-j) for j,v in enumerate(g)))
    return g
def check(c,r):
    g=gam(calc(c,r,0))
    if len(g)==3:return g if g[1]**2<4*g[0]*g[2] else None
    scale=(g[0]/g[-1])**(1/(len(g)-1))
    a=[float(v/g[0])*scale**i for i,v in enumerate(g)]
    rr=np.roots(a[::-1])
    if max(abs(rr.imag))>1.e-6*max(1,max(abs(rr))):return g
def go():
    random.seed(336);start=time.monotonic();n=0; invalid=0
    for i in range(100000):
        r=random.randrange(5,15)
        def geom(k):
            q=random.choice([2,4,16,256])
            if random.randrange(2):return P(k,q),q
            return U(k,random.randint(k,k+2*q)),q
        b,q=geom(random.randint(1,r-2))
        if random.randrange(2):
            d,p=geom(random.randint(1,min(6,r-b[1])))
            b=T(random.randint(max(b[1],d[1]),b[1]+d[1]),(b,d)); q=max(p,q)
        for _ in range(random.randint(1,4)):
            if b[1]>=r:break
            q=q**random.choice([1,1,2,4])
            if q.bit_length()>110:q=2**128
            b=C(random.randint(1,r-b[1]),q,b)
        if b[1]<5:continue
        for rank in set([b[1],random.randint(5,b[1])]):
            g=check(b,rank); n+=1
            if g:
                print("possible",b,rank,g,flush=True)
                return
        if i%80==0:F.cache_clear();layers.cache_clear()
        if time.monotonic()-start>175:break
    print('tested',n)
go()
```
