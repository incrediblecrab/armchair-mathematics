```python
from math import comb,log,exp
from functools import lru_cache as memo
from itertools import combinations
import random,time,numpy as np,sympy as sp
def C(n,k):return comb(n,k) if 0<=k<=n else 0
@memo(None)
def boolean(j):
    if not j:return (1,)
    return recur(j,[(j-i,comb(j,i),boolean(i)) for i in range(j)],False)
def recur(r,sub,top):
    p=[0]*(r+2)
    for d,c,h in sub:
        u=c if d%2 else -c
        for j,b in enumerate(h):
            z=u*b;p[j]+=z;p[j+d+1]-=z
    for j in range(1,r+1):p[j]+=p[j-1]
    if not top:return tuple(p[:r+1])
    for d,c,h in sub:
        u=-c if d%2 else c
        for j,b in enumerate(h):p[j+d]+=u*b
    assert not p[r] and p[:r]==p[r-1::-1]
    return tuple(p[:r])
@memo(None)
def flatF(k,h,t):
    r=k+t
    if k==0 or k==h:return boolean(r)
    sub=[(r-i, sum(C(h,j)*C(t,i-j) for j in range(k)),boolean(i)) for i in range(r)]
    sub += [(t-i,C(t,i),flatF(k,h,i)) for i in range(t)]
    return recur(r,sub,False)
def gam(h):
    g=[];d=len(h)-1
    for j in range(d//2+1):g.append(h[j]-sum(v*comb(d-2*i,j-i) for i,v in enumerate(g)))
    return tuple(g)
@memo(None)
def pol(r,n,h,k):
    t=n-h
    sub=[(r-i,sum(C(h,j)*C(t,i-j) for j in range(min(i+1,k))),boolean(i)) for i in range(r)]
    sub += [(r-k-i,C(t,i),flatF(k,h,i)) for i in range(r-k)]
    return gam(recur(r,sub,True))
@memo(None)
def uni(r,n):
    return gam(recur(r,[(r-i,comb(n,i),boolean(i)) for i in range(r)],True))
def chk(g,tag):
    global tests,near
    tests+=1
    d=len(g)-1
    if min(g)<=0:return
    l=(log(g[0])-log(g[-1]))/d
    rt=np.roots([exp(log(v)+i*l-log(g[0])) for i,v in reversed(list(enumerate(g)))])
    if max(abs(rt.imag)/(1e-100+abs(rt.real)))>1e-6:
        t=sp.Symbol("t"); f=sp.Poly.from_list(g[::-1],t)
        if sum(m for _,m in f.intervals())<d:
            print("nonreal candidate",tag,g,flush=True);raise SystemExit
    z=sorted(abs(rt))
    cl=min(v/u-1 for u,v in zip(z,z[1:]))
    if cl<near[0]:near=(cl,tag)
near=(1e9,None);tests=0; rng=random.Random(93873);start=time.monotonic()
for it in range(30000):
    if time.monotonic()-start>228:break
    R=rng.randint(5,28); dual=rng.randrange(2)
    n=R+rng.randint(2,min(R+1,19)) if dual else R+rng.choice([1,3,8,17,40,120,1000,10**6])
    r=n-R if dual else R
    base=uni(R,n); left=C(n,r-1)
    g=list(base); choices=[]
    for j in range(rng.randint(1,5)):
        if not left:break
        h=rng.randint(r,min(n-1,r+rng.choice([0,5,20,10000000])))
        # capacity via disjoint (r-1)-shadows and minimum union
        m=left//C(h,r-1)
        if 2*h>n+r-2:m=min(m,1)
        if not m:continue
        count=rng.choice([m,1,rng.randint(1,m)])
        k=n-h-1 if dual else r-1
        new=pol(R,n,n-h if dual else h,k)
        choices.append((h,count))
        g=[a+count*(b-c) for a,b,c in zip(g,new,base)]
        left-=count*C(h,r-1)
        chk(g,(R,n,dual,choices.copy()))
print('paving and dual candidate profiles',tests,'closest',near)
```
