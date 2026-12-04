```python
from itertools import combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
from math import comb, factorial, prod
import numpy as np
import time

# Entire near-vertex slice: ten cells equal 8, five more terms anywhere
# in the remaining fourteen cells. Classify all 11- through 15-cell
# completions simultaneously, using exact transportation cuts as bitsets.
start=time.monotonic()
rowmaps=[[sum(1<<p[i] for i in range(4) if (m>>i)&1) for m in range(16)]
         for p in permutations(range(4))]
orbits=Counter()
for c in combinations_with_replacement(range(16),6):
    if sum(m.bit_count() for m in c)!=10: continue
    key=min(tuple(sorted(f[m] for m in c)) for f in rowmaps)
    orbits[key]+=factorial(6)//prod(factorial(n) for n in Counter(c).values())
assert sum(orbits.values())==comb(24,10)

extras=np.zeros((comb(18,5),14),dtype=np.int8)
for k,c in enumerate(combinations_with_replacement(range(14),5)):
    for j in c: extras[k,j]+=1
N=len(extras); ALL=(1<<N)-1
def pack(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
by_size={h:pack(np.count_nonzero(extras,axis=1)==h) for h in range(1,6)}
unit=[[ALL]+[pack(extras[:,j]>=h) for h in range(1,6)] for j in range(14)]
@lru_cache(None)
def ge(m,h):
    if h<=0: return ALL
    if not m or h>5: return 0
    if m.bit_count()>7: return ALL^ge(16383^m,6-h)
    v=m&-m; j=v.bit_length()-1
    if v==m: return unit[j][h]
    return ge(m^v,h) | unit[j][h] | union_parts(m^v,j,h)
def union_parts(m,j,h):
    z=0
    for a in range(1,h): z|=unit[j][a]&ge(m,h-a)
    return z

def masks(n):
    return np.array([[(m>>j)&1 for j in range(n)] for m in range(1,1<<n)],dtype=np.int16)
M,J=masks(4),masks(6)
R=9*np.array([r for r in product(range(6),repeat=4) if sum(r)==5],dtype=np.int16)
C=9*np.array([c for c in product(range(4),repeat=6) if sum(c)==5],dtype=np.int16)
rneed=R@M.T; cneed=C@J.T
def classify(key):
    x=8*np.array([[(m>>i)&1 for m in key] for i in range(4)],dtype=np.int16)
    free=list(zip(*np.where(x==0)))
    pos=np.zeros((4,6),dtype=int)
    for k,(i,j) in enumerate(free): pos[i,j]=1<<k
    rect=M@pos@J.T
    caps=M@x; base=caps@J.T
    ri=np.flatnonzero(np.maximum(0,R-x.sum(1)).sum(1)<=5)
    ci=np.flatnonzero(np.maximum(0,C-x.sum(0)).sum(1)<=5)
    unresolved=ALL
    for j in ci:
        rr=ri[(rneed[ri]<=np.minimum(caps,C[j]).sum(1)+5).all(1)]
        for i in rr:
            need=rneed[i,:,None]+cneed[j]-45-base
            active=need>0
            if not active.any(): return 0,True,None
            ms=rect[active]; hs=need[active]
            if (ms==0).any(): continue
            accept=unresolved
            for m,h in zip(ms,hs):
                accept &= ge(int(m),int(h))
                if not accept: break
            unresolved ^= accept
            if not unresolved: return 0,False,None
    k=(unresolved&-unresolved).bit_length()-1
    y=x.copy()
    for v,(i,j) in zip(extras[k],free): y[i,j]+=v
    # Recheck the first survivor independently with all row cuts, with no
    # pruning by the core or by the size of the surplus.
    assert y.sum()==85 and (y==8).sum()==10
    cap=M@y
    assert not any((rneed<=np.minimum(cap,c).sum(1)).all(1).any() for c in C)
    return unresolved,False,y.tolist()

count=Counter(); core=Counter(); example=None; done=0
for key,mult in sorted(orbits.items()):
    if time.monotonic()-start>247: break
    bad,early,y=classify(key)
    core["core suffices" if early else ("some unresolved" if bad else "all extensions suffice")]+=mult
    for h,v in by_size.items():
        count[10+h,"unresolved"]+=(bad&v).bit_count()*mult
        count[10+h,"excluded"]+=(v.bit_count()-(bad&v).bit_count())*mult
    if example is None and bad:
        example=y
        print("first explicit divisible-margin sieve boundary:",example,flush=True)
    done+=1
print("processed ten-full-cell core orbits",done,"of",len(orbits),"labelled core counts",dict(core))
for h,v in by_size.items():
    n=10+h
    print("support",n,"excluded",count[n,"excluded"],"need actual label relations",count[n,"unresolved"],
          "full stratum",comb(24,10)*v.bit_count())
print("total certified N45>0 for arbitrary additive labels",
      sum(count[n,"excluded"] for n in range(11,16)))
```
