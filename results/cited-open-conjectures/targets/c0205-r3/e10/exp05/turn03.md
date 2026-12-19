```python
from functools import lru_cache
from itertools import combinations
from collections import Counter
import numpy as np

rows = [4120,100,521,1044,98,67,42,14352,1601,1412,2316,12432,10369,802]
adj = [[v for v in range(14) if row >> v & 1] for row in rows]
E = [(u,v) for u,ns in enumerate(adj) for v in ns]
free = [(0,12),(2,0),(2,3),(3,2),(3,4),(5,0),(6,3),(8,6),(8,9),(8,10),
        (9,2),(9,7),(9,8),(9,10),(10,2),(10,3),(10,8),(10,11),(12,0),(13,8),(13,9)]
bit = {e: (1 << free.index(e)) if e in free else 0 for e in E}
heavy = [e for e in E if len(adj[e[0]]) > 3 and sum(e[1] in ns for ns in adj) > 3]
protected = {(12,0),(8,6)}

def parity_systems(e):
    u,v = e
    groups = []
    for w in adj[u]:
        if w == v:
            continue
        paths = set()
        def visit(x, interior, s):
            for y in adj[x]:
                t = s ^ bit[x,y]
                if y == v:
                    paths.add((interior,t ^ bit[e]))
                elif y != u and not (interior >> y & 1):
                    visit(y,interior | (1 << y),t)
        visit(w,1 << w,bit[u,w])
        groups.append(sorted(paths))
    a,b,c = sorted(groups,key=len)
    @lru_cache(None)
    def compatible(m):
        return sum(1 << i for i,(n,_) in enumerate(c) if not m & n)
    eqs = set()
    for m,p in a:
        for n,q in b:
            if m & n:
                continue
            hits = compatible(m) & compatible(n)
            while hits:
                z = hits & -hits
                eqs.add(tuple(sorted({p,q,c[z.bit_length()-1][1]})))
                hits ^= z
    return eqs

def packed(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

def unpack(m,n):
    b = np.frombuffer(m.to_bytes((n+7)//8,"little"),dtype=np.uint8)
    return np.unpackbits(b,bitorder="little",count=n)

ids = np.arange(1 << 21,dtype=np.uint32)
ones = [packed((ids >> i & 1).astype(np.uint8)) for i in range(21)]
@lru_cache(128)
def odd(m):
    if not m:
        return 0
    z = m & -m
    return ones[z.bit_length()-1] ^ odd(m^z)

full = (1 << len(ids))-1
live = full
for e in heavy:
    if e in protected:
        continue
    can = full
    for system in parity_systems(e):
        miss = 0
        for p in system:
            miss |= odd(p)
        can &= miss
    live &= can
    print("parity screen",e,"individual",can.bit_count(),"joint",live.bit_count(),flush=True)
ids = ids[unpack(live,len(ids)).astype(bool)]
assert len(ids) == 38720
odd.cache_clear()
del ones, full, live, can

# Each bit in a reachability label is one distinct signing. A conditional
# arc transmits only the bits of the signings in which that arc exists.
def expansion(ids, skip=None):
    allbits = (1 << len(ids))-1
    fixed, conditional = [], []
    for (u,v),b in bit.items():
        flip = packed(((ids & b) != 0).astype(np.uint8)) if b else 0
        for i in (0,1):
            if (u,v) == skip and i == 0:
                continue
            for j,gate in ((i,allbits ^ flip),(1-i,flip)):
                if not gate:
                    continue
                x,y = u+14*i,v+14*j
                if gate == allbits:
                    fixed.append((x,y))
                else:
                    conditional.append((x,y,gate))
    return fixed,conditional

def reach(graph,d,start,allbits):
    fixed = [(x,y) for x,y in graph[0] if x not in d and y not in d]
    cond = [(x,y,m) for x,y,m in graph[1] if x not in d and y not in d]
    r = [0]*28
    r[start] = allbits
    while True:
        old = r.copy()
        for x,y in fixed:
            r[y] |= r[x]
        for x,y,m in cond:
            r[y] |= r[x] & m
        if r == old:
            return r

ds = [frozenset(c) for size in range(3) for c in combinations(range(28),size)]
assert len(ds) == 407
g = expansion(ids)
rg = ([(y,x) for x,y in g[0]],[(y,x,m) for x,y,m in g[1]])
allbits = (1 << len(ids))-1
strong = allbits
fail_incidence = Counter()
for d in ds:
    k = [v for v in range(28) if v not in d]
    f = reach(g,d,k[0],allbits)
    r = reach(rg,d,k[0],allbits)
    ok = allbits
    for v in k:
        ok &= f[v] & r[v]
    fail_incidence[len(d)] += (allbits ^ ok).bit_count()
    strong &= ok
print("407 deletions per survivor; failed (signing,deletion) incidences by size:",
      sorted(fail_incidence.items()),"strong signings:",strong.bit_count(),flush=True)
ids = ids[unpack(strong,len(ids)).astype(bool)]
if len(ids):
    allbits = (1 << len(ids))-1
    score = np.zeros(len(ids),dtype=np.uint8)
    witnesses = {}
    for e in heavy:
        u,v = e
        flip = packed(((ids & bit[e]) != 0).astype(np.uint8))
        stay = allbits ^ flip
        g = expansion(ids,skip=e)
        crit = 0
        cuts = []
        for d in ds:
            if u in d:
                continue
            allowed = (stay if v not in d else 0) | (flip if v+14 not in d else 0)
            if not (allowed & ~crit):
                continue
            r = reach(g,d,u,allbits)
            hit = allowed & ~((r[v] & stay) | (r[v+14] & flip)) & ~crit
            if hit:
                cuts.append((sorted(d),hit))
                crit |= hit
        if e in protected:
            assert crit == allbits
        witnesses[e] = cuts
        score += unpack(crit,len(ids))
        print("critical among strong screen survivors",e,crit.bit_count(),flush=True)
    hist = np.bincount(score,minlength=11)
    i = int(np.argmax(score))
    print("critical-heavy-orbit histogram, bins 0..10:",hist.tolist())
    print("best mask:",int(ids[i]),"critical orbits:",int(score[i]),
          "representative cuts (lift labels v+14*i):",
          {e:next((d for d,m in cuts if m >> i & 1),None) for e,cuts in witnesses.items()})
```
