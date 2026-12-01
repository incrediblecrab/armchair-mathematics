```python
from functools import lru_cache
from collections import Counter
from math import comb, log, exp
import random, numpy as np

# Frame matroid of the full gain expansion of a graph, with all joints included.
# A flat has a zero block and balanced blocks; a balanced block of size b has
# q^(b-1) choices of potentials, modulo simultaneous translation.
def run(adj,qs):
    n=len(adj);V=(1<<n)-1
    @lru_cache(None)
    def connected(s):
        x=s&-s
        while True:
            y=x;t=x
            while t:
                a=t&-t;t-=a;y|=adj[a.bit_length()-1]&s
            if y==x:return y==s
            x=y
    @lru_cache(None)
    def parts(s):
        if not s:return [()]
        out=[];a=s&-s;u=s
        while u:
            if u&a and connected(u):out.extend((u,)+p for p in parts(s^u))
            u=(u-1)&s
        return out
    # compressed lower-interval types: a type is determined by the multiset
    # of its proper lower types, with multiplicities (sufficient for chains).
    out=[]
    for q in qs:
        R=[];L=[];F=[];memo={}
        def add(r,c):
            key=r,tuple(sorted(c.items()))
            if key in memo:return memo[key]
            i=memo[key]=len(R);R.append(r);L.append({**c,i:1})
            d=[0]*(r+2)
            for j,m in c.items():
                gap=r-R[j];w=m*(-1)**(gap+1)
                for k,v in enumerate(F[j]):d[k]+=w*v;d[k+gap+1]-=w*v
            a=0
            for k in range(r+1):a+=d[k];d[k]=a
            F.append(d[:-1] if r else [1]);return i
        zero=add(0,{})
        @lru_cache(None)
        def pair(i,j):
            if i==zero:return j
            if j==zero:return i
            c=Counter()
            for a,x in L[i].items():
                for b,y in L[j].items():
                    if (a,b)!=(i,j):c[pair(min(a,b),max(a,b))]+=x*y
            return add(R[i]+R[j],c)
        def mul(vals):
            i=zero
            for j in vals:i=pair(min(i,j),max(i,j))
            return i
        @lru_cache(None)
        def gr(s):
            if s.bit_count()<=1:return zero
            c=Counter(mul(gr(u) for u in p) for p in parts(s) if len(p)>1)
            return add(s.bit_count()-1,c)
        @lru_cache(None)
        def frame(s):
            if not s:return zero
            c=Counter();z=s
            while z:
                z=(z-1)&s
                for p in parts(s^z):
                    i=mul([frame(z)]+[gr(u) for u in p])
                    c[i]+=q**((s^z).bit_count()-len(p))
            return add(s.bit_count(),c)
        i=frame(V);h=list(F[i])
        for j,c in L[i].items():
            if j==i:continue
            gap=n-R[j]
            for k,v in enumerate(F[j]):h[k+gap]+=(-1)**gap*c*v
        assert h.pop()==0 and h==h[::-1]
        g=[]
        for k in range((n+1)//2):
            g.append(h[k])
            for a in range(n-2*k):h[k+a]-=g[-1]*comb(n-1-2*k,a)
        w=np.roots(np.array(g[::-1],dtype=float)/g[0])
        score=-1 if any(abs(x.imag)>abs(x)*1e-7 for x in w) else min((b-a)/(a+b) for a,b in zip(sorted(-w.real),sorted(-w.real)[1:]))
        out.append((score,q,g))
        pair.cache_clear();gr.cache_clear();frame.cache_clear()
    return out
rr=random.Random(9217);best=1;ct=0
for it in range(120):
    n=rr.choice([6,7,7,8]);p=rr.uniform(.13,.96);adj=[0]*n
    for i in range(n):
        for j in range(i):
            if rr.random()<p:adj[i]|=1<<j;adj[j]|=1<<i
    vals=run(adj,[1,4,50,100000])
    ct+=len(vals);v,q,g=min(vals)
    if v<best:best=v;ex=n,adj,q,g
    if v<0:break
print("tested",ct,"closest",best,ex)
```
