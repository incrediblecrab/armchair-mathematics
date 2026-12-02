```python
from collections import Counter
from functools import cache
from itertools import product

# First take every mask containing the outer pentagon and any subset
# of the seven other internal edges. Forwarded spokes are ordinary here.
O = [(i,(i+1)%5) for i in range(5)]
I = [(5+i,5+(i+2)%5) for i in range(5)]
E = O + I + [(3,8),(4,9)]
edges = [(1<<u)|(1<<v) for u,v in E]
bits = lambda x: (j for j in range(x.bit_length()) if x>>j & 1)
N = 64
# z records which forwarded edges have equal endpoints, incoming first.
ports = (5,6,7,0,1,2)
cost = [sum(1<<ports[j] for j in bits(z)) for z in range(64)]
allow = [sum(1<<z for z,d in enumerate(cost) if not d&u) for u in range(1024)]
spins = []
for c in range(1024):
    a,b = c&7,(c>>5)&7
    same = sum(1<<j for j,(u,v) in enumerate(E) if not ((c>>u)^(c>>v))&1)
    pairs = [(((b^7)^(z&7))+8*b, a+8*((a^7)^(z>>3))) for z in range(64)]
    spins.append((same,1<<c.bit_count(),pairs))

def table(mask):
    T = [{} for _ in range(N)]
    for same,weight,pairs in spins:
        busy = 0
        for j in bits(same & ~mask):
            if busy & edges[j]:
                break
            busy |= edges[j]
        else:
            used = {busy}
            for j in bits(mask & ~same):
                u,v = E[j]
                used = {d|t for d in used for t in (1<<u,1<<v) if not d&t}
                if not used:
                    break
            ok = 0
            for d in used:
                ok |= allow[d]
            while ok:
                t = ok & -ok
                x,y = pairs[t.bit_length()-1]
                T[x][y] = T[x].get(y,0) | weight
                ok ^= t
    return T

# Bit k in a matrix entry means k original black vertices are attainable.
@cache
def add_support(a,b):
    if a.bit_count() > b.bit_count():
        return add_support(b,a)
    s = 0
    while a:
        t = a & -a
        s |= b << (t.bit_length()-1)
        a ^= t
    return s

def square(T):
    U = [{} for _ in range(N)]
    for x,row in enumerate(T):
        dest = U[x]
        for y,a in row.items():
            for z,b in T[y].items():
                dest[z] = dest.get(z,0) | add_support(a,b)
    return U

P = table(0)
P2 = square(P)
pumps = lambda T2: {x for x in range(N) if T2[x].get(x,0) & (1<<10)}
px = pumps(P2)
stats, raw, failures = Counter(), Counter(), []
arc_range, pump_range = [], []
for extra in range(128):
    mask = 31 + (extra<<5)
    Q = table(mask)
    Q2 = square(Q)
    qy = pumps(Q2)
    arc_range.append(sum(w.bit_count() for row in Q for w in row.values()))
    pump_range.append(len(qy))
    for p,A in enumerate((P,P2),1):
        for q,B in enumerate((Q,Q2),1):
            center = 5*(p+q)
            exact = extensible = 0
            for x,row in enumerate(A):
                for y,a in row.items():
                    b = B[y].get(x,0)
                    if b:
                        w = add_support(a,b)
                        exact |= w
                        if x in px and y in qy:
                            extensible |= w
            def intersection(w):
                return tuple(d for d in (-2,0,2) if w & (1<<(center+d//2)))
            raw[p,q,intersection(exact)] += 1
            targets = intersection(extensible)
            stats[p,q,targets] += 1
            if not targets:
                failures.append((extra,p,q,intersection(exact)))
print("plain weighted arcs, two-step zero-pump states:",
      sum(w.bit_count() for row in P for w in row.values()),len(px))
print("128 decorated tables: weighted arc range", (min(arc_range),max(arc_range)),
      "two-step zero-pump state count range",(min(pump_range),max(pump_range)))
print("exact base target slices (p,q,slices):mask count",sorted(raw.items()))
print("base target slices admitting independent +2 length pumps:",sorted(stats.items()))
print("unresolved (extra mask,p,q,raw slices):",failures)
```
