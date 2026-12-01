```python
from math import comb, log, exp
from functools import lru_cache
import random,time,numpy as np,sympy as sp
rng=random.Random(82692)
@lru_cache(None)
def ins(m):
    # descent mask after inserting a new minimum after j entries
    a=np.arange(1<<max(0,m-1),dtype=np.int32)
    return tuple((a&((1<<max(j-1,0))-1))|((a&~((1<<j)-1))<<1)|(1<<(j-1) if j else 0)
                 for j in range(m+1))
@lru_cache(None)
def sets(m):
    return [np.array([((1<<(m-1))-1)^s for s in range(1<<(m-2)) if s.bit_count()==k and not s&(s<<1)],dtype=int) for k in range((m-1)//2+1)]
def flag(qs,exact=False):
    a=np.ones(1,dtype=object if exact else float)
    for m,q in enumerate(qs,1):
        b=np.zeros(1<<m,dtype=a.dtype)
        if exact:
            for j,u in enumerate(ins(m)):np.add.at(b,u,a*q**j)
        else:
            for j,u in enumerate(ins(m)):
                b+=np.bincount(u,weights=a,minlength=1<<m)*float(q)**(j-m)
            b/=b.max()
        a=b
    return [sum(a[s]) for s in sets(len(qs)+1)]
def check(qs):
    g=flag(qs);d=len(g)-1
    if not min(g)>0:return None
    l=(log(g[0])-log(g[-1]))/d
    rt=np.roots([exp(log(v)+i*l-log(g[0])) for i,v in reversed(list(enumerate(g)))])
    if max(abs(rt.imag)/(1e-100+abs(rt.real)))>1e-6:
        g=flag(qs,True)
        x=sp.Symbol("x");p=sp.Poly.from_list(list(reversed(g)),x)
        if sum(m for _,m in p.intervals())<d:
            print("EXACT nonreal q-insertion family",qs,g,flush=True);raise SystemExit
    z=sorted(abs(rt))
    return min(v/u-1 for u,v in zip(z,z[1:]))
print("PG(4,2) gamma",flag((2,2,2,2),True),flush=True)
start=time.monotonic();near=(1e9,None);tot=0
while tot<18000 and time.monotonic()-start<225:
    r=rng.randint(5,14)
    qs=tuple(rng.choice([1,1,1,2,2,3,4,8,16,256,2**16]) for _ in range(r-1))
    s=check(qs);tot+=1
    if s is not None and s<near[0]:near=s,qs
print("searched",tot,"closest",near)
``` 

