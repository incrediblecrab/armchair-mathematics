```python
from math import comb
from itertools import product
from functools import lru_cache
import random,time
import numpy as np
import sympy as sp

# Series expansions: M is the dual of a parallel expansion of B.
# Upper intervals of L(M) are duals of coloopless restrictions of M*.
# Work with class multiplicities, not individual ground-set subsets.
def evaluate(cols,sizes,uniform=None):
    k=len(cols)
    @lru_cache(None)
    def rk(mask):
        if uniform is not None: return min(uniform,mask.bit_count())
        basis={}
        for i,v in enumerate(cols):
            if mask>>i&1:
                while v and v.bit_length() in basis: v^=basis[v.bit_length()]
                if v: basis[v.bit_length()]=v
        return len(basis)
    N=sum(sizes); R=N-rk((1<<k)-1)
    if R<5: return
    B=1<<(R*(N.bit_length()+R.bit_length()+3))
    W=[(-1)**(j+1)*((B**(j+1)-1)//(B-1)) for j in range(R+1)]
    states={}
    for v in product(*(range(d+1) for d in sizes)):
        mask=sum((a>0)<<i for i,a in enumerate(v))
        b=rk(mask); r=sum(v)-b
        if any(a==1 and rk(mask^(1<<i))<b for i,a in enumerate(v)): continue
        if not r: states[v]=(0,1); continue
        val=(-B)**r
        for u in product(*(range(a+1) for a in v)):
            if u not in states: continue
            t,c=states[u]; w=W[r-t]
            for a,l in zip(v,u): w*=comb(a,l)
            val+=w*c
        states[v]=(r,val)
    if sizes not in states: return
    val=states[sizes][1]; h=[]
    for i in range(R): val,a=divmod(val,B); h.append(a)
    assert h==h[::-1] and not val
    g=[]
    for i in range((R-1)//2+1):
        a=h[i]; g.append(a)
        for j in range(R-2*i): h[i+j]-=a*comb(R-1-2*i,j)
    assert not any(h)
    return g

rng=random.Random(31012); start=time.monotonic(); best=(2,None); count=0
while time.monotonic()-start<85 and count<6000:
    k=rng.randrange(3,10); d=rng.randrange(2,min(k,6))
    u=d if rng.random()<.58 else None
    cols=tuple(range(k)) if u else tuple(rng.sample(range(1,1<<d),k)) if k<1<<d else tuple(rng.choices(range(1,1<<d),k=k))
    sizes=tuple(rng.choices([1,1,1,2,2,3,4,6,9,13],k=k))
    if np.prod([comb(i+2,2) for i in sizes])>450000: continue
    g=evaluate(cols,sizes,u)
    if not g: continue
    count+=1
    scale=(g[0]/g[-1])**(1/(len(g)-1))
    w=[a/g[0]*scale**i for i,a in enumerate(g)]
    z=np.sort(np.roots(w[::-1]))
    s=-1 if max(abs(z.imag))>1.e-7 else min(np.diff(z.real)/-z.real[:-1])
    if s<0:
        t=sp.symbols('t'); P=sp.Poly.from_list(g[::-1],t)
        if sum(mult for _,mult in P.intervals())<P.degree():
            print("EXACT FAILURE:",cols,sizes,u,g,flush=True)
            break
        s=0
    if s<best[0]: best=s,(cols,sizes,u,g)
print("Series expansions tested",count,"closest",best)
```
