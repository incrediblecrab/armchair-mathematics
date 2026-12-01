```python
from functools import cache
from itertools import product
from math import comb
import numpy as np, sympy as sp, time
z=sp.symbols('z')
@cache
def maps(r):
    # Insert the new maximum in position j (zero-based) of a permutation of length r.
    m=np.arange(1<<(r-1))
    out=[(m<<1)|1]
    for j in range(1,r):
        low=(1<<(j-1))-1
        out.append((m&low)|((m&~((1<<j)-1))<<1)|(1<<j))
    out.append(m)
    return out
@cache
def selections(r):
    return [np.array([m for m in range(1<<(r-2)) if not(m&(m<<1)) and m.bit_count()==k],dtype=int)
            for k in range((r-1)//2+1)]
def insert(f,r,b):
    if b==0:return np.r_[f,np.zeros_like(f)]
    out=np.zeros(1<<r)
    for j,inds in enumerate(maps(r)):
        out+=b**(r-j)*np.bincount(inds,weights=f,minlength=len(out))
    return out
def gamma(f,r):
    return [sum(f[s]) for s in selections(r)]
def exact(bs):
    f=np.array([1],dtype=object)
    for r,b in enumerate(bs,1):
        a=np.zeros(1<<r,dtype=object)
        for j,ind in enumerate(maps(r)):
            if b or j==r:np.add.at(a,ind,(b**(r-j))*f)
        f=a
    return gamma(f,len(bs)+1)
def check(g):
    g=np.trim_zeros(g,'b')
    if len(g)<3:return 0
    a=np.roots(g[::-1])
    return max(abs(a.imag)/np.maximum(1e-250,abs(a)))
t0=time.time();cand=[];repeat=0;worst=0;allct=0
def dfs(bs,f):
    global repeat,worst,allct
    r=len(bs)+1
    if r>=5:
        g=gamma(f,r);v=check(g);allct+=1
        if v>1.e-6:
            h=exact(bs);p=sp.Poly.from_list(h[::-1],z).sqf_part()
            if p.count_roots(-sp.oo,0)!=p.degree():
                print("FOUND LIMIT",bs,h,flush=True);raise SystemExit
            repeat+=1
        worst=max(worst,v)
    if r<14 and time.time()-t0<230:
        for b in (0,1):dfs(bs+(b,),insert(f,r,b))
dfs((),np.array([1.]))
print('allct',allct,'repeated root suspects',repeat,'worst',worst)
```

