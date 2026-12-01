```python
from itertools import combinations
from functools import lru_cache
import random, time
from math import comb
import numpy as np
from scipy.sparse import csr_matrix

print("""A class we can rule out exactly: paving matroids. Write d=r-1. Splitting flags at their coatom gives
gamma(H*_M)=sum_H gamma(F*_{M|H})-gamma(F*_{trunc M}).
Indeed beta_M(U union {d})=sum_H beta_[0,H](U)-beta_trunc(M)(U) for U subset [d-1]. In the paving case every term on the right is for a uniform matroid of rank d. By Prop. 6.10 the weight of the kth common-interlacing polynomial is sum_H C(|H|-1-k,d-1-k)-C(n-1-k,d-1-k). This is nonnegative: fix the first k+1 elements, adjoin them to each (d-1-k)-subset avoiding them, then take the closure of this independent d-set. In the resulting hyperplane the subset still avoids its first k+1 elements. Thus no paving matroid works, including sparse paving and Steiner-system constructions.""")

def prepare(r):
    # All binary linear subspaces, stored as bit sets of vectors, including 0.
    levels=[[1]]
    def translate(b,v):
        t=0
        while b:
            l=b&-b; b-=l; t|=1<<((l.bit_length()-1)^v)
        return t
    N=2**r
    for j in range(1,r):
        new=set()
        for b in levels[-1]:
            rem=((1<<N)-1)^b
            while rem:
                v=(rem&-rem).bit_length()-1
                c=translate(b,v); rem^=c; new.add(b|c)
        levels.append(sorted(new))
    inc={}
    parents={}
    for j in range(1,r):
        for i in range(1,j):
            row=[]; col=[]
            for a,x in enumerate(levels[j]):
                ch=[k for k,y in enumerate(levels[i]) if x&y==y]
                row.extend([a]*len(ch)); col.extend(ch)
            inc[i,j]=csr_matrix((np.ones(len(row),dtype=np.int64),(row,col)),shape=(len(levels[j]),len(levels[i])))
    relevant=[s for s in range(1<<(r-2)) if s&(s<<1)==0]
    def ranksel(pts):
        act=[None]+[np.array([bool((b&pts)) for b in levels[1]])]
        for j in range(2,r):
            # Spans iff the intersection spans at least two distinct hyperplanes.
            act.append(inc[j-1,j].dot(act[-1].astype(np.int64))>=2)
        fa=[1]; states=[None]
        for mask in range(1,1<<(r-1)):
            j=mask.bit_length()
            old=mask^(1<<(j-1)); i=old.bit_length()
            w=act[j].astype(np.int64) if not old else act[j]*inc[i,j].dot(states[old])
            fa.append(int(w.sum())); states.append(w)
        for i in range(r-1):
            for m in range(1<<(r-1)):
                if m&(1<<i): fa[m]-=fa[m^(1<<i)]
        g=[0]*((r-1)//2+1)
        for s in relevant: g[s.bit_count()]+=fa[-1-s]
        return g
    return levels,ranksel

for r,num in [(5,3600),(6,2400)]:
    rng=random.Random(31003+r)
    levels,fun=prepare(r); N=1<<r; best=(100,None); valid=0
    for rep in range(num):
        p=rng.choice([.05,.1,.2,.3,.5,.75,.9])
        vals=[rng.random()<p for _ in range(N)]
        for _ in range(rng.randrange(8)):
            j=rng.randrange(2,r); flat=rng.choice(levels[j]); den=rng.random()
            for v in range(1,N):
                if (flat>>v)&1: vals[v]=rng.random()<den
        pts=sum(1<<v for v in range(1,N) if vals[v])
        if any(pts&f==pts for f in levels[-1]): continue
        g=fun(pts); valid+=1
        z=g[1]**2/(4*g[0]*g[2])
        if z<best[0]: best=z,(pts,g)
        if g[1]**2<4*g[0]*g[2]: break
    print("binary rank",r,"full-rank samples",valid,"min quadratic ratio (failure <1)",best)
```

