```python
from functools import cache
from collections import Counter
from math import comb, log, gcd
import numpy as np, sympy as sp, random, time

# Blow up each point of B into all q lifts through a new central
# direction. Keep (mode 1) or discard (mode 0) the central point.
# Choose nested finite fields; old representations embed in new ones.
def rk(t): return t[0]
def PG(r,q): return (r,'P',q if r>1 else 1)
def lift(t,q,mode):
    if not rk(t):return PG(mode,1)
    if mode and t[1]=='P' and (rk(t)==1 or t[2]==q):return PG(rk(t)+1,q)
    return (rk(t)+1,'L',q,mode,t)
def tr(t,r):
    if rk(t)<=r:return t
    if r<=1:return PG(r,1)
    return (r,'T',t if t[1]!='T' else t[2])
@cache
def G(n,k,q):return 1 if k==0 or k==n else G(n-1,k-1,q)+q**k*G(n-1,k,q)
@cache
def down(t):
    r,m,*args=t
    if m=='P':
        q,=args
        return {PG(i,q):G(r,i,q) for i in range(r+1)}
    if m=='T':
        return {**{u:w for u,w in down(args[0]).items() if rk(u)<r},t:1}
    q,b,T=args
    l=Counter()
    for u,w in down(T).items():
        l[u]+=w*q**rk(u)
        if b or rk(u):l[lift(u,q,b)]+=w
    return dict(l)
@cache
def pol(t):
    r=rk(t)
    if r==0:return (1,)
    p=[0]*(r+1)
    for u,m in down(t).items():
        d=r-rk(u)
        if d<=0:continue
        for i,b in enumerate(pol(u)):
            z=m*(-1)**(1+d)*b
            for j in range(i,i+d+1):p[j]+=z
    return tuple(p)
def calc(t,r):
    p=[0]*r
    for u,m in down(t).items():
        d=r-rk(u)
        if d<=0:continue
        for i,b in enumerate(pol(u)):
            z=m*(-1)**(1+d)*b
            for j in range(i,i+d):p[j]+=z
    assert p==p[::-1]
    g=[]
    for i in range((r+1)//2):
        a=p[i];g.append(a)
        for j in range(r-2*i):p[i+j]-=a*comb(r-1-2*i,j)
    return g
x=sp.Symbol("x")
def chk(g):
    ls=np.array(list(map(log,g)));d=len(g)-1
    z=np.roots(np.exp(ls-ls[0]+np.arange(d+1)*(ls[0]-ls[-1])/d)[::-1])
    if max(abs(u.imag/u) for u in z)>1e-5:
        B=sp.Poly.from_list([a//gcd(*g) for a in g[::-1]],x).sqf_part()
        if B.count_roots(-sp.oo,0)<B.degree():return -1
    zz=sorted(map(abs,z));return min(b/a-1 for a,b in zip(zz,zz[1:]))
ct=0;best={}; start=time.monotonic(); random.seed(233)
while time.monotonic()-start<210:
    n=random.randrange(3,19); q=random.choice([2,3,5,17,101])
    t=PG(n,random.choice([1,q]))
    for k in range(random.randint(2,8)):
        if q<2**32 and random.random()<.30:q=q**random.choice([2,3])
        t=lift(t,q,random.randrange(2))
        if random.random()<.17:t=tr(t,random.randint(max(2,rk(t)-4),rk(t)))
    if rk(t)<5:continue
    for r in set([rk(t),random.randint(5,rk(t))]):
        g=calc(t,r);m=chk(g);ct+=1
        if m<0: print('FOUND',t,r,g,flush=True);raise SystemExit
        if m<best.get(r,(999,))[0]:best[r]=(m,t)
    if ct%19<2:
        for f in (down,pol):f.cache_clear()
print(ct)
for r,(m,t) in sorted(best.items()):print(r,round(m,6),t if r in (5,10) else "")
```
