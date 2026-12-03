```python
from itertools import combinations
from functools import lru_cache, reduce
from operator import or_
import numpy as np

rows = [4120,100,521,1044,98,67,42,14352,1601,1412,2316,12432,10369,802]
V = range(14)
adj = [[v for v in V if rows[u] >> v & 1] for u in V]
E = [(u,v) for u in V for v in adj[u]]
U,W,S = {7,11,12},{1,5,6},{4,13}
pins = {(u,v) for u,v in E if (u in U and v in U|S) or (u in W|S and v in W)}
parent = list(V)
def root(x):
    while x != parent[x]:
        x = parent[x]
    return x
def join(u,v):
    a,b = root(u),root(v)
    if a == b:
        return False
    parent[a] = b
    return True
for p in sorted(pins):
    join(*p)
norm = [p for p in E if p not in pins and join(*p)]
free = [p for p in E if p not in pins and p not in norm]
bit = dict.fromkeys(E,0)
bit.update({e:1<<i for i,e in enumerate(free)})
assert (len(pins),len(norm),len(free)) == (22,6,21)
print("zero normalizations:",norm,"free bits LSB first:",free,flush=True)

# A check that does not depend on signs: after removing both other U
# vertices and a->4, does the base stay strong, with a pinned weak
# path between a and 4? In a finite double cover of a strong digraph,
# each weak component is strong.
for a in [7,11]:
    K = set(V)-(U-{a})
    edges = [(x,y) for x,y in E if x in K and y in K and (x,y)!=(a,4)]
    sizes = []
    for G in [edges,[(v,u) for u,v in edges]]:
        R = {a}
        for _ in K:
            R.update([y for x,y in G if x in R])
        sizes.append(len(R))
    assert sizes == [len(K)]*2
    assert {(a,13),(13,1),(4,1)} <= pins
    print("base deletion",a,"->4 and",sorted(U-{a}),"out/in reach sizes",sizes)

def triples(e):
    u,v = e
    groups = []
    for w in adj[u]:
        if w == v:
            continue
        paths = []
        def dfs(x,interior,sign):
            for y in adj[x]:
                if y == v:
                    paths.append((interior,sign ^ bit[x,y] ^ bit[e]))
                elif y != u and not interior >> y & 1:
                    dfs(y,interior | (1<<y),sign ^ bit[x,y])
        dfs(w,1<<w,bit[u,w])
        groups.append(sorted(set(paths)))
    assert len(groups) == 3
    A,B,C = sorted(groups,key=len)
    @lru_cache(None)
    def compatible(m):
        return sum(1<<i for i,(n,_) in enumerate(C) if not m&n)
    constraints = set()
    count = 0
    for m,p in A:
        cm = compatible(m)
        for n,q in B:
            if m&n:
                continue
            hits = cm & compatible(n)
            count += hits.bit_count()
            while hits:
                z = hits & -hits
                r = C[z.bit_length()-1][1]
                # All three sign differences must vanish to reject.
                # Canonicalize their span over GF(2).
                basis = []
                for x in sorted({p,q,r},reverse=True):
                    for y in basis:
                        x = min(x,x^y)
                    if x:
                        basis = sorted([min(y,y^x) for y in basis]+[x],reverse=True)
                constraints.add(tuple(basis))
                hits ^= z
    return count,sorted(constraints,key=lambda b:(len(b),sum(x.bit_count() for x in b),b))

def pack(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

def screen(ids,constraints):
    size = len(ids)
    if not size:
        return ids
    ones = [pack(((ids>>i)&1).astype(np.uint8)) for i in range(21)]
    @lru_cache(384)
    def odd(m):
        if not m:
            return 0
        lo = m & -m
        return ones[lo.bit_length()-1] ^ odd(m^lo)
    live = (1<<size)-1
    for bs in constraints:
        live &= reduce(or_,(odd(m) for m in bs),0)
        if not live:
            break
    odd.cache_clear()
    keep = np.unpackbits(np.frombuffer(live.to_bytes((size+7)//8,"little"),dtype=np.uint8),
                         bitorder="little",count=size).astype(bool)
    return ids[keep]

heavy = [e for e in E if len(adj[e[0]])>3 and sum(e[1] in ns for ns in adj)>3]
protected = {(12,0),(8,6)}
ids = np.arange(1<<21,dtype=np.uint32)
for e in [p for p in heavy if p not in protected]:
    cnt,eqs = triples(e)
    before = len(ids)
    ids = screen(ids,eqs)
    print("arc, distinct bypass triples, distinct parity systems, before, surviving:",
          e,cnt,len(eqs),before,len(ids),flush=True)
print("total survivors",len(ids),"first 50",ids[:50].tolist(),flush=True)
```
