```python
from pathlib import Path
from tempfile import mkdtemp
from itertools import combinations, product
from collections import Counter
import os

work = Path(mkdtemp(prefix="lr_unit_ties_", dir=".")).resolve()
src = r'''
from itertools import combinations, product
from collections import Counter
from functools import lru_cache
import numpy as np

@lru_cache(None)
def lr(a,b,c,cap=None):
    if len(a)!=len(c) or sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)):
        return 0
    cells=[(r,j) for r in range(len(a)) for j in range(c[r]-1,a[r]-1,-1)]
    used=[0]*len(b)
    fill={}
    def rec(t):
        if t==len(cells): return 1
        r,j=cells[t]
        lo=fill.get((r-1,j),-1)+1
        hi=min(fill.get((r,j+1),len(b)-1),r)
        ans=0
        for v in range(lo,hi+1):
            if used[v]==b[v] or (v and used[v]>=used[v-1]): continue
            fill[r,j]=v
            used[v]+=1
            ans+=rec(t+1)
            used[v]-=1
            del fill[r,j]
            if cap is not None and ans>=cap: return cap
        return ans
    return rec(0)

@lru_cache(None)
def horn(n):
    rows=[]
    for r in range(1,n):
        subsets=list(combinations(range(n),r))
        shapes={s:tuple(s[u]-u for u in reversed(range(r))) for s in subsets}
        byarea={}
        for s in subsets: byarea.setdefault(sum(shapes[s]),[]).append(s)
        for i,j in product(subsets,repeat=2):
            for k in byarea.get(sum(shapes[i])+sum(shapes[j]),()):
                if lr(shapes[i],shapes[j],shapes[k],2)==1:
                    rows.append((i,j,k))
    return rows

@lru_cache(None)
def cost(m,n):
    run=1
    v=0
    for i in range(n-1):
        if m>>i&1: run=1
        else: v+=run; run+=1
    return v

def corners(m):
    # Tail row p=0 denotes parent row 2. Need a strict preceding parent gap.
    return tuple(i for i in range(7) if m>>i&1)

def shifted(m,p,unit):
    v=m>>1
    if p<6: v|=1<<p
    if p and unit: v &= ~(1<<(p-1))
    return v

def supports():
    good=[m for m in range(128) if cost(m,8)<=9]
    for a,b,c in product(good, repeat=3):
        if not b&1 or cost(a,8)+cost(b,8)+cost(c,8)>13: continue
        yield a,b,c

def generic_d(a,b,c,p,u):
    return 15-cost(shifted(a,p,u),7)-cost(b>>1,7)-cost(c>>1,7)
'''
(work/"common.py").write_text(src)
exec(compile(src,"common.py","exec"))
h7,h8=horn(7),set(horn(8))
lift=lambda s:(0,)+tuple(x+1 for x in s)
assert all(tuple(map(lift,t)) in h8 for t in h7)
print("workspace",work)
print("number of Horn inequalities by subset size",Counter(len(i) for i,j,k in h7),Counter(len(i) for i,j,k in h8))
print("tail lower Weyls, zero-based omitted indices (i,j,k=i+j-6)",
      sum(len(i)==6 for i,j,k in h7))
stats=Counter()
needs=Counter()
for a,b,c in supports():
    stats["oriented"]+=1
    ps=corners(a)
    if len(ps)>3 or (a&1 and b.bit_count()>3):
        stats["at least four classes in one orientation"]+=1
        continue
    if a&1 and a>b: continue
    stats["remaining up to input swap"]+=1
    ds=[generic_d(a,b,c,p,True) for p in ps]
    # Relaxation: allow any subset of classes to acquire a Weyl tie and
    # become points. One-unit gaps maximize tail plateau cost.
    assert len(ds)>=2
    from itertools import combinations as choose
    t=next(t for t in range(len(ds)+1) if any(
        sum(1 if q in T else max(1,min(4,d+1)) for q,d in enumerate(ds))<=3
        for T in choose(range(len(ds)),t)))
    needs[len(ps),t]+=1
print("support screen",dict(stats))
print("(classes, minimum number needing ties) before joint feasibility",sorted(needs.items()))
```
