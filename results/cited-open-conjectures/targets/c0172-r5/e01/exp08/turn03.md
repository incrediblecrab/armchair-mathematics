```python
from collections import Counter, defaultdict, deque
from functools import lru_cache, reduce
from itertools import product
from operator import or_
import numpy as np

# Explicit notched sector: begin with wheel triangle h,x0,y0. Layer i adds
# rung xi,yi, either diagonal of the quadrilateral between consecutive rungs,
# and either, both or neither longitudinal side edge. Omitting a side edge
# deletes an outer boundary edge, so no nontriangular bounded face is created.
# Endpoints x0,y0 are the cyclic seams. Allow every depth and notch pattern.
cells = []
for diag, sides in product(range(2), range(4)):
    edges = [(0,3) if diag == 0 else (1,2)]
    edges += [(j,2+j) for j in range(2) if sides >> j & 1]
    cells.append(tuple(edges))

# A suffix records the two exposed colors and the exact color masks strictly
# above the exposed rung. The exposed vertices themselves are not checked yet.
# Keep their numbers of upward neighbors so low degrees are treated exactly.
idx = np.arange(4096, dtype=np.int32)
u, v, mu, mv = idx >> 10, (idx >> 8) & 3, (idx >> 4) & 15, idx & 15
bit = [1 << i for i in range(4)]
pop = np.array([m.bit_count() for m in range(16)], dtype=np.int32)
def pack(x,y,a,b):
    return (x << 10) | (y << 8) | (a << 4) | b

@lru_cache(None)
def prep(j,du,dv):
    E = cells[j]
    dx,dy,pu,pv = [sum(i in t for t in E) for i in range(4)]
    upper = [1 << u, 1 << v]
    a,b = [reduce(or_, (upper[w-2] for z,w in E if z == i), 0)
           for i in range(2)]
    mats = []
    for x,y in product(range(4),repeat=2):
        lower = [bit[x],bit[y]]
        ku,kv = [reduce(or_, (lower[z] for z,w in E if w == i), 0)
                 for i in (2,3)]
        ok = ((pop[(1 << v) | mu | ku] >= min(3,1+pu+du)) &
              (pop[(1 << u) | mv | kv] >= min(3,1+pv+dv)))
        mats.append(np.where(ok,pack(x,y,a,b),4096).astype(np.int16))
    return (dx,dy),np.stack(mats)

base = ((0,0),tuple(pack(x,y,0,0) for x,y in product(range(4),repeat=2)))
paths = {base:()}
todo = deque([base])
while todo:
    (du,dv), rec = state = todo.popleft()
    I = np.array(rec, dtype=np.int32)
    for j in range(8):
        d,mat = prep(j,du,dv)
        out = np.unique(mat[:,I])
        new = (d,tuple(map(int,out[out != 4096])))
        if new not in paths:
            paths[new] = (j,) + paths[state]  # ordered hub to outer tip
            todo.append(new)
    if len(paths) > 4000:
        raise RuntimeError("closure size limit")
print("Suffix closure complete. States by shortest depth:",
      sorted(Counter(map(len,paths.values())).items()),
      "transitions checked:",8*len(paths),flush=True)

subs = [[t for t in range(16) if t&s == t] for s in range(16)]
@lru_cache(None)
def term(l,r,a,b):
    rows = sum(1 << (64*(16*l+i)) for i in range(16) if (a|i).bit_count() >= 3)
    outs = sum(1 << (16*r+j) for j in subs[b])
    return rows*outs

def relation(records):
    D = [0]*16
    for l,r,a,b,h in records:
        D[h] |= term(l,r,a,b)
    return tuple(reduce(or_,(D[t] for t in range(16) if t&s == s),0)
                 for s in range(15))

def bottom(rec):
    for z in rec:
        x,y,a,b = z>>10,(z>>8)&3,(z>>4)&15,z&15
        yield x,y,1|bit[y]|a,1|bit[x]|b,bit[x]|bit[y]

old_edges = {
"W":("01","02","12"),
"P71":("01","02","12","13","14","23","24","34"),
"P50":("01","02","03","12","13","14","15","23","24","25","45"),
"P31":("01","02","03","04","13","14","24","34"),
"P45":("01","02","03","04","13","23","24","34"),
"P66":("01","02","03","13","14","23","24","34"),
"P11":("01","02","03","04","05","13","14","24","25","34","45"),
"P59":("01","02","03","13","14","15","23","25","34","35","45"),
"P29":("01","02","03","04","13","14","15","24","25","34","45")
}
def brute(E):
    n = 1+max(max(t) for t in E)
    N = [[a+b-i for a,b in E if i in (a,b)] for i in range(n)]
    ans = set()
    for c in product(range(4),repeat=n-1):
        col = (0,)+c
        m = [reduce(or_,(bit[col[w]] for w in ns),0) for ns in N]
        if all(m[i].bit_count() >= min(3,len(N[i])) for i in range(3,n)):
            ans.add((col[1],col[2],m[1],m[2],m[0]))
    return ans
old = {relation(brute([tuple(map(int,s)) for s in E])):name
       for name,E in old_edges.items()}

def build(word):
    E = [(0,1),(0,2),(1,2)]
    for i,j in enumerate(word):
        E += [(3+2*i,4+2*i)]
        E += [(1+2*i+a,1+2*i+b) for a,b in cells[j]]
    return E

new = {}
for (d,rec),word in paths.items():
    exact = set(bottom(rec))
    if len(word) <= 2:
        assert brute(build(word)) == exact
    T = relation(exact)
    if T not in new or len(word) < len(new[T]):
        new[T] = word

def below(A,B):
    return all(a&b == a for a,b in zip(A,B))
unc = {T:w for T,w in new.items() if not any(below(A,T) for A in old)}
print("Distinct completed notch relations:",len(new),
      "not containing an old basis relation:",len(unc),flush=True)
allrels = {**{T:("N",w) for T,w in new.items()},**old}
minimal = {}
for T in sorted(allrels,key=lambda A:sum(x.bit_count() for x in A)):
    if not any(below(A,T) for A in minimal):
        minimal[T] = allrels[T]
print("Joint minimal basis:",list(minimal.values()),flush=True)
for T,tag in minimal.items():
    if isinstance(tag,tuple):
        print("new minimal sector",tag,"edges",build(tag[1]),flush=True)
```
