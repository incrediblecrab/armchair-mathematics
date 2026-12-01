```python
from math import comb
from functools import cache
from itertools import accumulate
import numpy as np
import random

def proper_subsets(s):
    t=(s-1)&s
    while t:
        yield t
        t=(t-1)&s
    if s: yield 0

def gam(h):
    a=list(h); d=len(a)-1; out=[]
    for j in range(d//2+1):
        v=a[j];out.append(v)
        for k in range(d-2*j+1):a[j+k]-=v*comb(d-2*j,k)
    assert not any(a)
    return out

def trial(W):
    n=len(W)
    @cache
    def tree(s):
        if s.bit_count()==1:return 1
        vs=[i for i in range(n) if s>>i&1]
        # integer matrix tree determinant via Bareiss
        a=[[(sum(W[i][t] for t in vs) if i==j else -W[i][j]) for j in vs[:-1]] for i in vs[:-1]]
        u=1
        for k in range(len(a)-1):
            b=a[k][k]
            if not b:return 0
            for i in range(k+1,len(a)):
                for j in range(k+1,len(a)):
                    a[i][j]=(b*a[i][j]-a[i][k]*a[k][j])//u
            u=b
        return a[-1][-1]
    @cache
    def forest(s):
        if not s:return (1,)
        a=[0]*s.bit_count();low=s&-s
        for t in (s,*proper_subsets(s)):
            if not t&low:continue
            u=tree(t);k=t.bit_count()-1
            if u:
                for i,v in enumerate(forest(s^t)):a[k+i]+=u*v
        return tuple(a)
    @cache
    def rows(s,b):
        r=s.bit_count()+b; a=[[0]*(k+1) for k in range(r)]
        for t in (s,*proper_subsets(s)):
            j=t.bit_count()
            for u,v in enumerate(forest(s^t)):
                if not v:continue
                for d in range(b+1):
                    k=j+u+d
                    if k>=r:continue
                    mult=v*comb(b,d)
                    for i,w in enumerate(F(t,u+d)):a[k][i]+=w*mult
        return a
    def calc(a,r,aug):
        delta=[0]*(r+aug+1)
        for k,row in enumerate(a[:r]):
            for i,v in enumerate(row):
                z=v*(-1)**(r-k+1)
                delta[i]+=z;delta[i+r-k+aug]-=z
        return tuple(accumulate(delta[:-1]))
    @cache
    def F(s,b):
        r=s.bit_count()+b
        return calc(rows(s,b),r,1) if r else (1,)
    A=rows((1<<n)-1,0)
    out={}
    for r in range(5,n+1):
        g=gam(calc(A,r,0))
        assert min(g)>0
        if len(g)==3:s=(g[1]**2-4*g[0]*g[2])/g[1]**2
        else:
            z=np.roots([v/max(g) for v in reversed(g)])
            if any(z.imag):s=-max(abs(z.imag)/abs(z.real))
            else:
                z=np.sort(z.real);s=min(np.diff(z)/abs(z[:-1]))
        out[r]=s
        if s<0:print("candidate",r,W,g,flush=True);quit()
    for f in (forest,tree,rows,F):f.cache_clear()
    return out

rng=random.Random(7560);best={}
for n,N in [(5,120),(6,100),(7,75),(8,40),(9,10)]:
    for _ in range(N):
        W=[[0]*n for _ in range(n)]
        for i in range(n):
            for j in range(i):
                W[i][j]=W[j][i]=rng.choice((0,0,1,1,3,7,10**3,10**8))
        for r,s in trial(W).items():best[r]=min(best.get(r,2),s)
print(best)
```
