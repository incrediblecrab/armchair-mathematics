```python
from math import comb, log
from functools import cache
from collections import Counter
import itertools, random, time
import numpy as np
from sympy import Poly, symbols, oo
x=symbols('x')
types=[()];ranks=[0];idx={():0}
def add(c,r):
    t=tuple(sorted((i,v) for i,v in c.items() if v))
    if t not in idx:idx[t]=len(types);types.append(t);ranks.append(r)
    i=idx[t];assert ranks[i]==r
    return i
def full(a):return (*types[a],(a,1))
@cache
def B(r):return add({B(i):comb(r,i) for i in range(r)},r) if r else 0
@cache
def cone(a,q,tip=True):
    if not a:return B(1) if tip else 0
    c=Counter()
    for i,v in full(a):
        c[i]+=v*q**ranks[i]
        if i!=a and (i or tip):c[cone(i,q,tip)]+=v
    return add(c,ranks[a]+1)
@cache
def prod(a,b):
    if a>b:return prod(b,a)
    if a==0:return b
    c=Counter()
    for i,v in full(a):
        for j,w in full(b):
            if (i,j)!=(a,b):c[prod(i,j)]+=v*w
    return add(c,ranks[a]+ranks[b])
@cache
def trunc(a,r):
    return a if ranks[a]==r else add({i:v for i,v in types[a] if ranks[i]<r},r)
@cache
def gp(d):return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))
def calc(r,row):
    c=[0]*(r//2+1)
    for i,v in row:
        d=r-ranks[i];s=(-1)**(d+1)*v
        for j,b in enumerate(fg(i)):
            for k,u in enumerate(gp(d)):c[j+k]+=s*b*u
    return tuple(c)
@cache
def fg(a):return calc(ranks[a],types[a]) if a else (1,)
def hg(a):return calc(ranks[a]+1,full(a))[1:]
def score(g):
    if len(g)<3:return 0
    h=np.array([log(v) for v in g]);h-=h[0];h-=np.arange(len(g))*h[-1]/(len(g)-1)
    if np.max(h)>500:return 0
    z=np.roots(np.exp(h[::-1]))
    if np.any(np.abs(z.imag)>1.e-6*np.maximum(1e-250,abs(z))):
        p=Poly.from_list(g[::-1],x).sqf_part()
        if p.count_roots(-oo,0)<p.degree():return 2
        return 0
    z=sorted(abs(z))
    return max(4*(u/v)/(1+u/v)**2 for u,v in zip(z,z[1:]) if v)
# Recheck previous prospective hit unconditionally by exact real-root count.
a=B(1)
for e in [8,24,0,144,144,288,0,288,288]:a=cone(a,2**e)
g=hg(a);p=Poly.from_list(g[::-1],x).sqf_part()
print('old candidate:',p.degree(),p.count_roots(-oo,0),flush=True)
rng=random.Random(4798);best={};t0=time.time()
for it in range(12000):
    r=rng.randrange(5,14);s=rng.randrange(1,min(4,r))
    a=B(s);desc=[('B',s)];e=rng.choice([1,2,4,8]);q=2**e
    for j in range(s,r):
        op=rng.randrange(10)
        if op==0:
            a=prod(a,B(1));desc.append('coloop')
        else:
            if e<48 and rng.random()<.25:e*=rng.choice([2,3]);q=2**e
            tip=bool(rng.randrange(2))
            a=cone(a,q,tip);desc.append(('C',e,tip))
            if rng.randrange(6)==0:
                a=trunc(cone(a,q,tip),j+1);desc.append(('TC',e,tip))
    g=hg(a);v=score(g)
    if v>1:print('FOUND',desc,g,flush=True);break
    if r not in best or v>best[r][0]:best[r]=(round(v,8),desc)
    if len(types)>125000 or time.time()-t0>235:break
print(it+1,len(types),best)
```
