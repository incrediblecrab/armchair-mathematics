```python
from math import comb,log
from random import Random
from functools import lru_cache
import numpy as np
rng=Random(72)
@lru_cache(None)
def Q(n,k,q):
    if not 0<=k<=n:return 0
    if k==0 or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
# Flat types for projective petals glued along a common modular flat.
def flower(rs,qs,c,r):
    import itertools
    ids=sorted((h,t) for h in range(c+1) for t in itertools.product(*(range(s-c+1) for s in rs)) if h+sum(t)<r)
    ids.append((c,tuple(s-c for s in rs)))
    ids.sort(key=lambda i:sum(i[1])+i[0])
    ranks=[h+sum(t) for h,t in ids[:-1]]+[r]
    z=[]
    for j,(b,u) in enumerate(ids):
        row=[]
        for i,(a,t) in enumerate(ids[:j]):
            if a>b or any(s>v for s,v in zip(t,u)):continue
            val=Q(b,a,qs[0])
            for s,v,q in zip(t,u,qs):val*=Q(v,s,q)*q**((b-a)*s)
            row.append((i,val))
        z.append(row)
    return ranks,z
def gcalc(m):
    a,z=m;r=a[-1];ch=[1]
    for j in range(1,len(a)):ch.append(sum(v*ch[k] for k,v in z[j] if a[k]==a[j]-1))
    b=ch[-1].bit_length()+r+2;mask=(1<<b)-1
    w=[(-1)**(1+i)*sum(1<<(b*k) for k in range(i+1)) for i in range(r+1)]
    f=[1]
    for j in range(1,len(a)):f.append(sum(v*f[k]*w[a[j]-a[k]] for k,v in z[j]))
    h=f[-1]+sum((v*f[k]*(-1)**(r-a[k]))<<(b*(r-a[k])) for k,v in z[-1])
    h=[(h>>(i*b))&mask for i in range(r)]
    o=h.copy();g=[]
    for j in range((r-1)//2+1):
        v=h[j];g.append(v)
        for k in range(r-2*j):h[j+k]-=comb(r-1-2*j,k)*v
    assert not any(h)
    return g,o
def score(g):
    lg=[log(v) for v in g];sl=(lg[0]-lg[-1])/(len(g)-1)
    roots=sorted(np.roots(np.exp(np.array([v-lg[0]+i*sl for i,v in enumerate(lg)][::-1]))),key=lambda t:t.real)
    if any(abs(v.imag)>1e-8*abs(v.real) for v in roots):
        import sympy as sp
        f=sp.Poly.from_list(g[::-1],sp.Symbol('x')).sqf_part()
        if f.count_roots(-sp.oo,0)!=f.degree():return -1
    return min(log(abs(x/y)) for x,y in zip(roots,roots[1:]))
best={}
import time
start=time.time();trials=0
while time.time()-start<225:
    c=rng.choices([0,1,2,3,4],weights=[1,8,2,2,2])[0]
    qs=rng.choices([1,2,3,4,7,32,101,1024,10007,10**9+7],k=rng.randrange(2,5))
    if c>=2:qs=[qs[0]]*len(qs)
    rs=[c+rng.randrange(1,5 if len(qs)<4 else 4) for q in qs]
    R=sum(rs)-(len(rs)-1)*c
    if R<5:continue
    r=rng.randint(5,min(14,R))
    g,h=gcalc(flower(rs,qs,c,r));s=score(g);trials+=1
    if r not in best or s<best[r][0]:best[r]=(round(s,6),rs,qs,c)
    if s<0:print('HIT',r,rs,qs,c,h,flush=True);break
print(trials,best)
```
