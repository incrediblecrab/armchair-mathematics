```python
from math import comb,log,exp,prod
from functools import cache
from collections import Counter
import random,numpy as np
rng=random.Random(813)
# leaf=(), cone=(1,q,base), direct sum=(2,tuple(children))
def add(*ts):
    xs=tuple(sorted(z for t in ts for z in (t[1] if t and t[0]==2 else (t,)) if z))
    return () if not xs else xs[0] if len(xs)==1 else (2,xs)
def cone(q,t):
    return (1,q if t else 1,t)
@cache
def rank(t):
    if not t:return 0
    return 1+rank(t[2]) if t[0]==1 else sum(map(rank,t[1]))
@cache
def lower(t):
    if not t:return (((),1),)
    c=Counter()
    if t[0]==1:
        _,q,s=t
        for y,m in lower(s):
            c[y]+=m*q**rank(y)
            c[cone(q,y)]+=m
    else:
        c[()]=1
        for s in t[1]:
            e=Counter()
            for u,n in c.items():
                for v,m in lower(s):
                    e[add(u,v)]+=m*n
            c=e
    return tuple(c.items())
@cache
def fh(t,R):
    if not R:return (1,), (1,)
    p=[0]*(R+1);h=p.copy()
    for y,m in lower(t):
        k=rank(y);s=R-k
        if s<=0:continue
        m*=1 if s%2 else -1
        for i,a in enumerate(fh(y,k)[0]):
            v=m*a
            for j in range(i,i+s):h[j]+=v
            p[i+s]+=v
    return tuple(a+b for a,b in zip(p,h)),tuple(h[:-1])
def margin(h):
    d=len(h)-1;g=[]
    for j in range(d//2+1):
        g.append(h[j]-sum(comb(d-2*i,j-i)*g[i] for i in range(j)))
    if len(g)==3:
        a,b,c=g
        return (b*b-4*a*c)/(b*b)
    k=len(g)-1;l=(log(g[0])-log(g[-1]))/k
    z=np.roots([exp(log(a)-log(g[0])+l*j) for j,a in reversed(list(enumerate(g)))])
    sep=min(abs(a-b)/max(abs(a),abs(b)) for i,a in enumerate(z) for b in z[:i])
    return -sep if any(abs(a.imag)>abs(a)*1e-6 for a in z) else sep
def make(n,e):
    if n==1:return cone(1,())
    if rng.random()<0.57:
        f=rng.choice([1,1,1,2,4,8]);a=make(n-1,max(1,e//f))
        return cone(2**e,a)
    i=rng.randrange(1,n)
    return add(make(i,rng.choice([e,max(1,e//4)])),make(n-i,rng.choice([e,max(1,e//4)])))
best={}
for it in range(2200):
    r=rng.randrange(5,14);n=r+rng.choice([0,0,0,1,2])
    t=make(n,rng.choice([1,2,4,8,16,32,64]));h=fh(t,r)[1];m=margin(h)
    if r not in best or m<best[r][0]:best[r]=(float(m),repr(t))
    if m<0:print("candidate",r,t,h);break
    if it%100==99:
        fh.cache_clear();lower.cache_clear();rank.cache_clear()
else:print({r:round(v[0],6) for r,v in best.items()})
```
