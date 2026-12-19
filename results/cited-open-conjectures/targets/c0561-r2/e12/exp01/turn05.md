```python
from itertools import permutations, product, groupby
from collections import Counter
from functools import lru_cache
from math import lcm
from time import monotonic
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

# Finish the mixed missing-pair root. The forbidden tag is 01;
# the other three tags form a chain. Instead of listing all ways of
# deleting holes in its three dense fibers, cover them simultaneously.
# If a completion is not contained in the largest available rank plus
# the already forced members, branch on one more out-of-rank member.
start = monotonic()
V = [x for x in range(512) if x>>7 != 1]
v = np.array(V, dtype=np.int16)
G = csr_matrix(((v[:,None]&v[None,:])==v[:,None]) & (v[:,None]!=v[None,:]))
def bits(xs):
    return sum(1<<int(x) for x in xs)
def elems(b):
    while b:
        c = b & -b
        yield c.bit_length()-1
        b -= c
def incomparable(x,y):
    return (x&y) not in (x,y)
univ = bits(V)
nb = {x:bits(y for y in V if incomparable(x,y)) for x in V}
idx = {x:i for i,x in enumerate(V)}
rank = [bits(x for x in V if x.bit_count()==k) for k in range(10)]
@lru_cache(maxsize=30000)
def width(P):
    I = [idx[x] for x in elems(P)]
    if not I:
        return 0
    return len(I)-int(np.count_nonzero(maximum_bipartite_matching(
        G[I][:,I],perm_type="column")>=0))

def typ(x):
    return (x>>7,(x&127).bit_count())
def key(F):
    groups = [tuple(g) for _,g in groupby(sorted(F,key=typ),key=typ)]
    shape = tuple((typ(g[0]),len(g)) for g in groups)
    sig = min(tuple(sorted(sum(((x>>j)&1)<<i for i,x in enumerate(
                        h for block in order for h in block)) for j in range(7)))
              for order in product(*(permutations(g) for g in groups)))
    return shape,sig

def sub(s):
    t=s
    while True:
        yield t
        if not t:
            return
        t=(t-1)&s
probes = [(s,s.bit_count(),tuple(bits(x for x in V if x&s==t) for t in sub(s)),
           (1<<s)|(1<<(511^s))) for s in range(512) if s.bit_count() in (3,4)]
def margins(F,L):
    fix=bits(F)
    full=fix|L
    n=full.bit_count()
    if n<86:
        return {}
    H=n-86
    den=lcm(*range(1,H+1)) if H else 1
    events=[]
    val=0
    for s,k,cells,anchor in probes:
        if not all(full&c for c in cells):
            continue
        a=k==4 and bool(full&anchor)
        w=48 if k==3 else 14*(1+a)
        val+=w
        for c in cells:
            if not fix&c and (L&c).bit_count()<=H:
                events.append((L&c,w))
        if a and not fix&anchor and (L&anchor).bit_count()<=H:
            events.append((L&anchor,14))
    out={}
    for h in range(H+1):
        costs=Counter()
        for e,w in events:
            k=e.bit_count()
            if k<=h:
                for x in elems(e):
                    costs[x]+=w*den//k
        loss=sum(sorted(costs.values(),reverse=True)[:h])//den
        out[n-h]=756+63*35+val-loss-84*(n-h)
    return out

seen=set()
ct=Counter()
worst={}
bad=[]
depths=Counter()
def visit(F,P):
    if monotonic()-start>215:
        raise TimeoutError
    K=key(F)
    if K in seen:
        return
    seen.add(K)
    ct["width nodes"]+=1
    if len(F)+width(P)<86:
        return
    depths[len(F)]+=1
    r=max(range(10),key=lambda j:(P&rank[j]).bit_count())
    L=P&rank[r]
    m=margins(F,L)
    if m:
        ct["rank containers"]+=1
        for n,b in m.items():
            worst[n]=min(b,worst.get(n,b))
            if b<0:
                bad.append((n,F,L,b))
    # Equal coordinate columns in F are interchangeable. An orbit
    # representative uses an initial segment in each equal-column block.
    signatures=[sum(((x>>j)&1)<<i for i,x in enumerate(F)) for j in range(7)]
    cells=[[j for j in range(7) if signatures[j]==s] for s in set(signatures)]
    prefixes=[{sum(1<<j for j in c[:t]) for t in range(len(c)+1)} for c in cells]
    masks=[sum(1<<j for j in c) for c in cells]
    for x in elems(P&~L):
        if all((x&b) in ps for b,ps in zip(masks,prefixes)):
            visit(F+(x,),P&nb[x])
complete=True
try:
    visit((),univ)
except TimeoutError:
    complete=False
print("mixed missing pair: complete",complete,"nodes",dict(ct),
      "width-surviving depths",sorted(depths.items()),"seconds",round(monotonic()-start,2))
print("N / minimum certified scaled margin",sorted(worst.items()))
print("number of unresolved container-size branches",len(bad))
if bad:
    print("first unresolved (N,forced masks,remaining layer masks,bound)",
          [(n,f,list(elems(L)),b) for n,f,L,b in bad[:2]])
```
