```python
# Full-gain graphic matroids with all joints. A flat has a zero block
# Z and a connected partition of the remaining vertices; each nonzero
# block B has q^(|B|-1) choices of gain labels modulo common scaling.
from functools import cache
from collections import Counter
from math import comb,log
import numpy as np, random, time

@cache
def reduce_graph(g):
    # Canonical for paths/cliques; cheap relabeling also gives cache hits.
    n=len(g); a=sorted(range(n),key=lambda i:(g[i].bit_count(),i))
    h=tuple(sum(((g[i]>>j)&1)<<k for k,j in enumerate(a)) for i in a)
    return h

@cache
def pat(g):
    n=len(g);out=Counter()
    neigh=[0]*(1<<n); connected=[False]*(1<<n)
    for s in range(1,1<<n):
        l=s&-s;neigh[s]=neigh[s-l]|g[l.bit_length()-1]
        a=l
        while (b:=(neigh[a]&s)|a)!=a:a=b
        connected[s]=(a==s)
    blocks=[]
    def visit(s,z):
        if not s:
            k=len(blocks)
            if 0<k<n:
                h=reduce_graph(tuple(sum(1<<j for j,b in enumerate(blocks) if i!=j and neigh[a]&b) for i,a in enumerate(blocks)))
                out[h,n-z-k]+=1
            return
        l=s&-s
        visit(s-l,z+1)
        a=s
        while a:
            if a&l and connected[a]:
                blocks.append(a);visit(s-a,z);blocks.pop()
            a=(a-1)&s
    visit((1<<n)-1,0)
    return out

@cache
def H(g,q):
    r=len(g);h=[(-1)**(r+1)]*r
    for (a,e),m in pat(g).items():
        d=r-len(a);w=(-1)**(d+1)*m*q**e
        for k,v in enumerate(H(a,q)):
            for j in range(k,k+d+1):h[j]+=w*v
    assert h==h[::-1] and min(h)>0
    return tuple(h)
def gam(h):
    g=[];d=len(h)-1
    for k in range(d//2+1):
        g.append(h[k]-sum(v*comb(d-2*j,k-j) for j,v in enumerate(g)))
    return g
def quality(g):
    z=[log(v) for v in g];a=(z[0]-z[-1])/(len(g)-1)
    z=[v-z[0]+k*a for k,v in enumerate(z)]
    rr=np.roots(np.exp(np.array(z[::-1])-max(z)))
    if any(v.imag!=0 or v.real>=0 for v in rr):return 0.
    rs=sorted(-rr.real);return min((b-a)/(a+b) for a,b in zip(rs,rs[1:]))
rng=random.Random(606);start=time.monotonic();best={};n=0
for it in range(500):
    r=rng.randint(5,8);p=rng.random()
    g=[0]*r
    for i in range(r):
        for j in range(i):
            if rng.random()<p:g[i]|=1<<j;g[j]|=1<<i
    g=reduce_graph(tuple(g))
    for q in [1,2,11,101,2**32]:
        h=H(g,q);gg=gam(h);v=quality(gg);n+=1
        if not v:print('candidate',g,q,h,gg,flush=True);raise SystemExit
        if v<best.get(r,(2,))[0]:best[r]=(v,g,q)
    if time.monotonic()-start>120:break
print('tested',n,'best',best)
```
