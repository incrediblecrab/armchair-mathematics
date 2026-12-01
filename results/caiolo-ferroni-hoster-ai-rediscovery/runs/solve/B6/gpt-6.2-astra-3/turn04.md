```python
from math import comb,prod
from itertools import product
from functools import lru_cache as memo
import numpy as np, random, time
@memo(None)
def G(n,k,q):
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
# ('p',rank,q), ('u',rank,n), ('t',rank,children)
def P(r,q): return ('p',r,q)
def U(r,n): return ('u',r,n)
Z=P(0,1)
def T(r,ch):
    ch=tuple(sorted(c for c in ch if c[1]))
    if not ch:return Z
    if len(ch)==1 and r==ch[0][1]:return ch[0]
    return ('t',r,ch)
@memo(None)
def layers(c):
    t,r,a=c
    if t=='p':return tuple((P(i,a) if i else Z,G(r,i,a)) for i in range(r))+((c,1),)
    if t=='u':return tuple((P(i,1) if i else Z,comb(a,i)) for i in range(r))+((c,1),)
    out={}
    for v in product(*(layers(s) for s in a)):
        d=sum(p[0][1] for p in v)
        if d<r:
            k=T(d,[p[0] for p in v])
            out[k]=out.get(k,0)+prod(p[1] for p in v)
    out[c]=1
    return tuple(out.items())
@memo(None)
def F(c):
    if not c[1]:return (1,)
    return calc(c,c[1],1)
def calc(c,r,aug):
    diff=[0]*(r+aug+1)
    for k,m in layers(c):
        d=r-k[1]
        if d<=0:continue
        t=m*(-1)**(d+1)
        for i,v in enumerate(F(k)):
            diff[i]+=t*v; diff[i+d+aug]-=t*v
    for i in range(1,len(diff)):diff[i]+=diff[i-1]
    return tuple(diff[:-1])
def gam(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(v*comb(d-2*j,i-j) for j,v in enumerate(g)))
    return g
best=(10000,None); ntest=0
def check(c,r):
    global best,ntest
    ntest+=1;g=gam(calc(c,r,0))
    if len(g)==3:
        z=g[1]**2/(g[2]*g[0])
        score=(z/4)**.5-1
        fail=g[1]**2<4*g[2]*g[0]
    else:
        scale=(g[0]/g[-1])**(1/(len(g)-1))
        roots=np.sort(np.roots([a/g[0]*scale**i for i,a in enumerate(g)][::-1]))
        score=min(abs(roots[:-1]/roots[1:]-1)); fail=max(abs(roots.imag))>1.e-7
    if fail:
        print("candidate",r,c,g,flush=True)
        return True
    if score<best[0]: best=score,(r,c,g)
def go():
    random.seed(41);start=time.monotonic()
    for i in range(100000):
        r=random.randrange(5,14)
        q=random.choice([2,4,32,256,2**14,2**24])
        def leaf():
            a=random.randrange(1,r+1)
            if random.randrange(2):return P(a,random.choice([1,2,q,q**2]))
            return U(a,max(a,int(q**random.choice([.5,1,1.5,2,3,4]))))
        a,b,d=leaf(),leaf(),leaf()
        k=random.randint(max(1,a[1]+b[1]-r),a[1]+b[1])
        mid=T(k,(a,b))
        if mid[1]+d[1]<r:continue
        c=T(r,(mid,d))
        if check(c,r):return
        if i%100==0:
            layers.cache_clear(); F.cache_clear()
        if time.monotonic()-start>235:break
go()
print(ntest,'tested; closest',best)
```
