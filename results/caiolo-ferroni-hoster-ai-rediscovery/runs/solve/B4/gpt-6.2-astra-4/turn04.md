```python
from math import comb, log, exp
from collections import Counter
from functools import cache
import random, numpy as np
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
def U(r,n):return add({B(i):comb(n,i) for i in range(r)},r) if r else 0
@cache
def cone(a,q):
    c=Counter()
    for i,v in full(a):
        c[i]+=v*q**ranks[i]
        if i!=a:c[cone(i,q)]+=v
    return add(c,ranks[a]+1)
@cache
def trunc(a,r):
    return a if ranks[a]==r else add({i:v for i,v in types[a] if ranks[i]<r},r)
@cache
def gp(d):return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))
def accum(c,A,B,v):
    for i,u in enumerate(A):
        for j,w in enumerate(B):c[i+j]+=u*w*v
@cache
def fg(a):
    r=ranks[a]
    if not r:return (1,)
    c=[0]*(r//2+1)
    for i,v in types[a]:
        d=r-ranks[i];accum(c,fg(i),gp(d),(-1)**(d+1)*v)
    return tuple(c)
def hg(a):
    r=ranks[a];c=[0]*((r+1)//2+1)
    for i,v in full(a):
        d=r+1-ranks[i];accum(c,fg(i),gp(d),(-1)**(d+1)*v)
    assert c[0]==0
    return tuple(c[1:])
def stats(g):
    a=(log(g[0])-log(g[-1]))/(len(g)-1)
    h=[exp(max(-745,min(500,log(v)-log(g[0])+i*a))) for i,v in enumerate(g)]
    z=np.roots(h[::-1])
    if max(abs(z.imag))>1.e-6:
        p=Poly.from_list(g[::-1],x)
        if p.sqf_part().count_roots(-oo,0)<p.sqf_part().degree():return 2
    z=sorted(abs(z))
    return max(4*(u/v)/(1+u/v)**2 for u,v in zip(z,z[1:]) if v)
random.seed(114)
best={};found=False
for k in range(1600):
    r=random.randrange(5,11);s=random.randrange(1,r)
    q=2**random.choice([1,2,3,4,8]);n=random.choice([s,s+1,s+3,s+100,500])
    p=U(s,n); desc=[('U',s,n)]
    for j in range(s,r):
        if random.randrange(3)==0 and q.bit_length()<150:q=q**random.choice([2,3])
        v=q
        if random.randrange(5)==0:v=1
        p=cone(p,v);desc.append(('C',v))
        if random.randrange(5)==0:
            p=trunc(cone(p,v),ranks[p]);desc.append(('TC',v))
    g=hg(p);v=stats(g)
    if r not in best or v>best[r][0]:best[r]=(v,desc)
    if v>=1:print("candidate",desc,g,flush=True);found=True;break
    if len(types)>70000:break
print("trials",k+1,"best",best,flush=True)
```
