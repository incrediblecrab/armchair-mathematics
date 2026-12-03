```python
import os, tempfile, ctypes.util, importlib.util
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="ktt7-"))
source = r'''
from itertools import combinations, combinations_with_replacement, permutations
from functools import lru_cache
import numpy as np

n = 7
def part(m):
    return tuple(sum((m >> j) & 1 for j in range(i,6)) for i in range(7))
def rev(m):
    return int(f"{m:06b}"[::-1],2)
def canon(t):
    return min(tuple(sorted(t)),tuple(sorted(map(rev,t))))
def gaps(m):
    return tuple((m >> j) & 1 for j in range(6))
def weight(g):
    return tuple(sum(g[i:]) for i in range(7))
def boundary(g):
    a,b,c = (weight(g[i:i+6]) for i in (0,6,12))
    q,r = divmod(sum(a+b+c),7)
    if r: return None
    return a,b,tuple(q-x for x in c[::-1])
def lr(a,b,c,cap=4,witness=False):
    a,b,c=map(tuple,(a,b,c))
    nr=max(len(a),len(c))
    a=a+(0,)*(nr-len(a)); c=c+(0,)*(nr-len(c))
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)):
        return [] if witness else 0
    cells=[(i,j) for i in range(nr) for j in range(c[i]-1,a[i]-1,-1)]
    pos={p:t for t,p in enumerate(cells)}
    top=[pos.get((i-1,j),-1) for i,j in cells]
    right=[pos.get((i,j+1),-1) for i,j in cells]
    entries=[-1]*len(cells); used=[0]*len(b); out=[]; count=0
    def dfs(k):
        nonlocal count
        if k==len(cells):
            count+=1
            if witness: out.append(tuple(x+1 for x in entries))
            return
        lo=entries[top[k]]+1 if top[k]>=0 else 0
        hi=entries[right[k]] if right[k]>=0 else len(b)-1
        for v in range(lo,hi+1):
            if used[v]==b[v] or (v and used[v]>=used[v-1]): continue
            used[v]+=1; entries[k]=v
            dfs(k+1)
            used[v]-=1
            if count>=cap: break
    dfs(0)
    return out if witness else count

@lru_cache(None)
def horns():
    rows=[]; labels=[]
    for r in range(1,7):
        sub=list(combinations(range(7),r))
        shp={u:tuple((x-i) for i,x in reversed(list(enumerate(u)))) for u in sub}
        val={u:tuple(7*sum(x<j for x in u)-r*j for j in range(1,7)) for u in sub}
        for I in sub:
            for J in sub:
                size=sum(shp[I])+sum(shp[J])
                for K in sub:
                    if sum(shp[K])!=size or lr(shp[I],shp[J],shp[K],2)!=1: continue
                    L=tuple(6-x for x in reversed(K))
                    rows.append(val[I]+val[J]+val[L]); labels.append((I,J,L))
    return np.array(rows,dtype=np.int32),labels

def loss(m):
    cuts=[0]+[j+1 for j in range(6) if m>>j&1]+[7]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(cuts,cuts[1:]))
def patterns():
    return [(15-sum(map(loss,t)),t) for t in combinations_with_replacement(range(1,64),3)
            if t==canon(t) and 7<=15-sum(map(loss,t))<=13]
def supports(t):
    return [6*i+j for i,m in enumerate(t) for j in range(6) if m>>j&1]
def binary_seeds():
    reps=[]
    for t in combinations_with_replacement(range(1,64),3):
        if canon(t)!=t: continue
        abc=boundary(sum(map(gaps,t),()))
        if abc is not None and lr(*abc)==4: reps.append(t)
    return sorted({p for t in reps for z in (t,tuple(map(rev,t))) for p in permutations(z)})
'''
(work/"exp.py").write_text(source)
import sys, time
sys.path.insert(0,str(work))
import exp
from collections import Counter
import numpy as np
start=time.monotonic()
A,lab=exp.horns()
P=exp.patterns()
S=exp.binary_seeds()
np.save(work/"seeds.npy",np.asarray(S,dtype=np.uint8))
print("workspace",work)
print("exact solver interfaces", {s:ctypes.util.find_library(s) for s in ("isl","z3","gmp")})
print("bindings", {s:bool(importlib.util.find_spec(s)) for s in ("islpy","z3","ppl","cdd")})
print("Horn rows by subset size", sorted(Counter(len(i) for i,j,k in lab).items()))
print("dimension-pattern counts before strict-feasibility test",sorted(Counter(d for d,t in P).items()))
print("binary four-tableau seeds (ordered, non-strict allowed) by support size",
      sorted(Counter(sum(m.bit_count() for m in t) for t in S).items()))
print("smallest seed and its four distinct LR reading words")
t=min(S,key=lambda t:(sum(m.bit_count() for m in t),t))
abc=exp.boundary(sum(map(exp.gaps,t),()))
print(t,abc,exp.lr(*abc,witness=True))
print("small-support target patterns",sorted(P,key=lambda z:(len(exp.supports(z[1])),z))[:12])
print("seconds",round(time.monotonic()-start,2))
```
