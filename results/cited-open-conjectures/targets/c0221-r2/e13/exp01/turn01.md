```python
from functools import lru_cache
from itertools import product
from collections import Counter
import os, tempfile, pathlib, time

# A private directory for reusable code and exact intermediate results.
work = pathlib.Path(tempfile.mkdtemp(prefix="g35-shapes-"))
print("WORK", work)
src = r'''
from functools import lru_cache
from itertools import combinations, product
from collections import Counter, defaultdict
from math import comb
import time

r = (0,0,1,1,2)
@lru_cache(None)
def comps(n,k):
    if k==1: return ((n,),)
    return tuple((i,)+u for i in range(n+1) for u in comps(n-i,k-1))
def shapes(n, cap=None, L=5):
    if n==0:
        yield ()
    elif L:
        for i in range(min(n, n if cap is None else cap),0,-1):
            for v in shapes(n-i,i,L-1):
                yield (i,)+v
def weights(N, extra=0):
    K=(N-sum(r))//3
    for a in comps(K-extra,5+extra) if K>=extra else ():
        yield tuple(x+3*y for x,y in zip(r,a)) + tuple(3*(1+y) for y in a[5:])
@lru_cache(None)
def strip(lam,k):
    # Interlacing shape after removing a horizontal strip.
    if not lam: return ((),) if not k else ()
    diffs=[x-y for x,y in zip(lam,lam[1:]+(0,))]
    out=[]
    def visit(i,left,v):
        if i==len(lam):
            if not left: out.append(tuple(x for x in v if x))
            return
        for d in range(min(diffs[i],left)+1):
            visit(i+1,left-d,v+(lam[i]-d,))
    visit(0,k,())
    return tuple(out)
@lru_cache(None)
def kost(lam,mu):
    if len(lam)>len(mu): return 0
    if not mu: return int(not lam)
    return sum(kost(v,mu[:-1]) for v in strip(lam,mu[-1]))
def dim(lam,w):
    return kost(lam, tuple(sorted((i for i in w if i),reverse=True)))
'''
(work/"g.py").write_text(src)
import sys
sys.path.insert(0,str(work))
from g import *
for N in (16,19):
    sh=[s for s in shapes(N) if len(s)>=3]
    ws=[list(weights(N,e)) for e in range(3)]
    dt=[[sum(dim(s,w) for w in W) for W in ws] for s in sh]
    print(N,"shapes",len(sh),"weight counts",list(map(len,ws)),
          "total dims",list(map(sum,zip(*dt))),"max dims",list(map(max,zip(*dt))))
    print("largest target blocks",sorted(zip(dt,sh),reverse=True)[:6])
```
