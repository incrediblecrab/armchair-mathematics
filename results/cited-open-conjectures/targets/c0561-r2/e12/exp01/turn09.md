```python
from itertools import permutations, product, groupby
from functools import lru_cache
from collections import Counter
from math import lcm
from time import monotonic
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

# One missing pair, forbidden 00. Branch on every selected point outside
# the largest rank. Inside a rank container, keep the three fiber sizes
# separate: killing a trace must pay its entire cost in EACH incident tag.
def bits(X): return sum(1<<int(x) for x in X)
def elems(v):
    while v:
        b=v&-v
        yield b.bit_length()-1
        v-=b
def sub(s):
    t=s
    while True:
        yield t
        if not t:return
        t=(t-1)&s
V=list(range(128,512))
v=np.array(V,dtype=np.int16)
G=csr_matrix(((v[:,None]&v[None,:])==v[:,None]) & (v[:,None]!=v[None,:]))
U=bits(V)
nb={x:bits(y for y in V if (x&y) not in (x,y)) for x in V}
ranks=[bits(x for x in V if x.bit_count()==i) for i in range(10)]
tagmask=[bits(range(128*t,128*(t+1))) for t in (1,2,3)]
@lru_cache(maxsize=20000)
def width(P):
    I=[x-128 for x in elems(P)]
    if not I:return 0
    return len(I)-int(np.count_nonzero(maximum_bipartite_matching(G[I][:,I],perm_type="column")>=0))
cells=[(s,s.bit_count(),[bits(x for x in V if x&s==t) for t in sub(s)],
        (1<<s)|(1<<(511^s))) for s in range(512) if s.bit_count() in (3,4)]
def typ(x):return x>>7,(x&127).bit_count()
def key(F):
    groups=[tuple(g) for k,g in groupby(sorted(F,key=typ),key=typ)]
    shape=tuple((typ(g[0]),len(g)) for g in groups)
    sig=min(tuple(sorted(sum(((x>>j)&1)<<i for i,x in enumerate(z for b in order for z in b))
                         for j in range(7)))
            for order in product(*(permutations(g) for g in groups)))
    return shape,sig

def certify(F,L,N):
    fix=bits(F); full=fix|L
    h=full.bit_count()-N
    if h<0:return None
    d=lcm(*range(1,h+1)) if h else 1
    val=0; raw=[]
    for s,k,cs,am in cells:
        if not all(c&full for c in cs):continue
        a=k==4 and bool(full&am)
        w=48 if k==3 else 14*(1+a)
        val+=w
        for c,price in [(c,w) for c in cs]+([(am,14)] if a else []):
            z=c&L
            if fix&c or z.bit_count()>h:continue
            pp=tuple(z&t for t in tagmask)
            raw.append((pp,tuple(v.bit_count() for v in pp),price))
    avail=[(L&t).bit_count() for t in tagmask]
    base=756+63*35+val-84*N
    worst=base
    for i in range(min(h,avail[0])+1):
        for j in range(min(h-i,avail[1])+1):
            H=(i,j,h-i-j)
            if H[2]>avail[2]:continue
            costs=[Counter() for _ in H]
            for pp,ns,price in raw:
                if any(n>b for n,b in zip(ns,H)):continue
                # One tag suffices to charge this lost event. Prefer the
                # tag whose loss would use the largest fraction of its holes.
                t=max((t for t in range(3) if ns[t]),key=lambda t:ns[t]*d//H[t])
                for x in elems(pp[t]):costs[t][x]+=price*d//ns[t]
            loss=sum(sum(sorted(c.values(),reverse=True)[:b]) for c,b in zip(costs,H))//d
            worst=min(worst,base-loss)
    return worst

start=monotonic()
floor=97
seen=set(); counts=Counter(); minima={}; bad=Counter(); ex={}
def visit(F,P):
    if monotonic()-start>230:raise TimeoutError
    K=key(F)
    if K in seen:return
    seen.add(K)
    w=len(F)+width(P)
    if w<floor:return
    counts[len(F)]+=1
    L=max((P&r for r in ranks),key=int.bit_count)
    for N in range(floor,min(99,len(F)+L.bit_count())+1):
        m=certify(F,L,N)
        minima[N]=min(m,minima.get(N,m))
        if m<0:
            bad[N]+=1
            ex.setdefault(N,(F,L.bit_count(),m))
    sig=[sum(((x>>j)&1)<<i for i,x in enumerate(F)) for j in range(7)]
    cc=[[j for j in range(7) if sig[j]==s] for s in set(sig)]
    ms=[sum(1<<j for j in c) for c in cc]
    pre=[{sum(1<<j for j in c[:i]) for i in range(len(c)+1)} for c in cc]
    for x in elems(P&~L):
        if all((x&m) in a for m,a in zip(ms,pre)):visit(F+(x,),P&nb[x])
complete=True
try:visit((),U)
except TimeoutError:complete=False
print("unbalanced pair complete",complete,"seconds",round(monotonic()-start,1),
      "width nodes",len(seen),"surviving depths",sorted(counts.items()))
print("minimum certified 14(6D9-t4)",minima,"unclosed container counts",dict(bad),
      "first residuals",ex)
```
