```python
from math import comb, log, exp
from functools import lru_cache as memo
from itertools import combinations
import random, numpy as np
rng=random.Random(27451)
@memo(None)
def subsets(s):
    out=[s]
    while s:
        s=(s-1)&out[0];out.append(s)
    return out
@memo(None)
def g(d):return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))
def add(o,b,c,m):
    for i,x in enumerate(b):
        for j,y in enumerate(c):o[i+j]+=x*y*m
def make(r,ns,R):
    allm=1<<r
    N=ns.copy()
    for i in range(r):
        for u in range(allm):
            if u>>i&1:N[u]+=N[u^(1<<i)]
    F={};C={}
    for u in range(allm):
        for w in reversed(subsets(u)): # w = U minus A
            a=u^w; d=w.bit_count()
            if d==0:F[a,u]=C[a,u]=(1,);continue
            v=[comb(N[u]-N[a],j) for j in range(R+1)]
            for x in subsets(w)[1:-1]:
                b=a^x;c=C[a,b];f=F[b,u];k=x.bit_count()
                for j in range(k,len(c)):
                    for l in range(min(len(f),R-j+1)):v[j+l]-=c[j]*f[l]
            F[a,u]=v[:d];C[a,u]=[0]*d+v[d:]
    @memo(None)
    def ff(u,s,d,h):
        if not d:return (1,)
        e=d-int(h);v=[0]*(e//2+1)
        for a in subsets(u):
            f=F[a,u];k=a.bit_count()
            for l in range(min(len(f),d-k)):
                if f[l]:
                    for i in range(min(s,d-1-k-l)+1):
                        j=k+l+i
                        add(v,ff(a,l+i,j,False),g(e-j),(-1)**(d-j+1)*f[l]*comb(s,i))
        return tuple(v)
    return ff(allm-1,0,R,True)
def measure(h):
    if len(h)==3:return 1-4*h[0]*h[2]/h[1]**2
    s=(log(h[0])-log(h[-1]))/(len(h)-1)
    co=[exp(log(x)-log(h[0])+i*s) for i,x in enumerate(h)]
    a=np.roots(co[::-1])
    if any(abs(x.imag)>abs(x)*1e-6 for x in a):
        import sympy as sp
        t=sp.symbols('t'); p=sp.Poly.from_list(h[::-1],t).sqf_part()
        if p.count_roots(-sp.oo,0)<p.degree():return -1
        return 1.
    a=sorted(-x.real for x in a)
    return min((y-x)/y for x,y in zip(a,a[1:]))
best=(1,None);n=0
for r,count in [(5,1700),(6,400),(7,100),(8,40),(9,8)]:
    for _ in range(count):
        ns=[int(i.bit_count()==1) for i in range(1<<r)]
        for t in range(rng.randint(1,r*2)):
            m=rng.randrange(1,1<<r)
            if m.bit_count()>1: ns[m]+=rng.choice([1,2,4,10,50,1000,10**6,10**12])
        R=rng.choice([r,max(5,r-1),max(5,r-2)])
        h=make(r,ns,R);w=measure(h);n+=1
        if w<best[0]:best=w,(r,R,[(i,v) for i,v in enumerate(ns) if v>1],h)
        if w<0:print('candidate',r,R,ns,h);quit()
    print(r,n,best,flush=True)
```
