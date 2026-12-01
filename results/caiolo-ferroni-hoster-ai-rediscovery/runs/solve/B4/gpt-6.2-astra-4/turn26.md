```python
from math import comb, log
from functools import cache
from itertools import product
from random import Random
import numpy as np, sympy as sp, time
rng=Random(967203); z=sp.Symbol("z"); t0=time.time()
@cache
def K(d):
    return tuple((-1)**(d+i+1)*comb(d-i,i) for i in range(d//2+1))
def calc(R,row):
    f=[0]*(R//2+1)
    for i,g,c in row:
        for j,b in enumerate(g):
            v=b*c
            for k,a in enumerate(K(R-i)):f[j+k]+=v*a
    return tuple(f)
def compute(D,N,R):
    h=len(D);top=(1<<h)-1
    union=[0]*(top+1)
    for s in range(1,top+1):union[s]=union[s&(s-1)]|D[(s&-s).bit_length()-1]
    rank=[v.bit_count() for v in union]
    @cache
    def flats(A):
        out=[]
        J=A
        while True:
            T=A^J
            inds=[i for i in range(h) if T>>i&1]
            cap={};s=T
            while s:
                cap[s]=rank[J|s]-rank[J]-1;s=(s-1)&T
            if all(v>=0 for v in cap.values()):
                counts=[0]*(rank[A]-rank[J]+1)
                def rec(j,k,w):
                    if j==len(inds):
                        counts[k]+=w;return
                    i=inds[j]
                    keys=[s for s in cap if s>>i&1]
                    mx=min(cap[s] for s in keys)
                    for a in range(mx+1):
                        rec(j+1,k+a,w*comb(N[i],a))
                        for s in keys:cap[s]-=1
                    for s in keys:cap[s]+=mx+1
                rec(0,0,1)
                out.extend((J,k,v) for k,v in enumerate(counts) if v)
            if not J:break
            J=(J-1)&A
        return out
    @cache
    def f(A,k):
        r=rank[A]+k
        if not r:return (1,)
        return calc(r,[(rank[J]+a+b,f(J,a+b),v*comb(k,b)) for J,a,v in flats(A)
                       for b in range(k+1) if rank[J]+a+b<r])
    row=[(rank[J]+k,f(J,k),v) for J,k,v in flats(top) if rank[J]+k<R]
    return calc(R+1,row+[(R,calc(R,row),1)])[1:]
best={};ct=0
while time.time()-t0<225:
    n=rng.randrange(5,15);h=rng.randrange(3,7);R=rng.randrange(5,n+1)
    D=tuple(sum(1<<i for i in rng.sample(range(n),rng.randrange(2,n))) for _ in range(h))
    u=0
    for v in D:u|=v
    if u.bit_count()<R:continue
    N=tuple(rng.choice([n+1,n+10,100,2**12,2**32,2**96]) for _ in range(h))
    g=compute(D,N,R);ct+=1
    if len(g)==3:
        score=4*g[0]*g[2]/g[1]**2
        if g[1]**2<4*g[0]*g[2]:
            print('FOUND',D,N,R,g,flush=True);break
    else:
        a=np.array([log(v) for v in g]);a-=a[0];a-=np.arange(len(g))*a[-1]/(len(g)-1)
        rt=np.roots(np.exp(a[::-1]))
        if any(abs(s.imag)>1.e-7*abs(s) for s in rt):
            p=sp.Poly.from_list(g[::-1],z).sqf_part()
            if p.count_roots(-sp.oo,0)<p.degree():
                print('FOUND',D,N,R,g,flush=True);break
        ss=sorted(abs(rt));score=max(4*(u/v)/(1+u/v)**2 for u,v in zip(ss,ss[1:]))
    if R not in best or score>best[R]:best[R]=score
print(ct,best)
```
