```python
from itertools import combinations, permutations
from functools import lru_cache
import networkx as nx
import numpy as np

P = nx.cycle_graph(5)
for path in [(4,5,6,0), (6,7,8,1), (8,9,10,2)]:
    nx.add_path(P,path)
five = (3,5,7,9,10)
C = P.copy()
nx.add_cycle(C,range(11,16))
C.add_edges_from(zip(range(11,16),five))
ok,emb = nx.check_planarity(C)
assert ok

def dihedral(p):
    return [s[i:]+s[:i] for s in (p,p[::-1]) for i in range(4)]

jobs = [("P",P,[p for k in range(5) for p in dihedral(five[:k]+five[k+1:])])]
for u,v in [(11,12),(0,1),(0,4)]:
    H = C.copy()
    H.remove_nodes_from((u,v))
    def after(a,b):
        ns = list(emb.neighbors_cw_order(a))
        j = ns.index(b)
        return tuple(ns[j+1:] + ns[:j])
    p = (3,5,13,15) if u==11 else after(u,v)+after(v,u)
    jobs.append((f"C-{u},{v}",H,dihedral(p)))

masks = tuple((1<<a)|(1<<b) for a,b in combinations(range(5),2))
idx = {b:i for i,b in enumerate(masks)}
perms = [{m:sum(1<<pi[k] for k in range(5) if m&(1<<k)) for m in masks}
         for pi in permutations(range(5))]
R = (3,12,17,6,24)
B = tuple(next(m for m in masks if not m&r and m not in (R[i-1],R[(i+1)%5]))
          for i,r in enumerate(R))
walk = (0,1,0,1,2,3,4)
rim = tuple(R[j] for j in walk)
inner = tuple(B[j] for j in walk)
assert all(not rim[i] & (rim[i-1]|inner[i]) for i in range(7))

# Each transition counts actual palette permutations, not just reachable masks.
@lru_cache(None)
def closed(signature):
    prod = np.eye(10,dtype=np.int64)
    for i in range(7):
        T = np.zeros((10,10),dtype=np.int64)
        for f in perms:
            a,b,c,d = (f[z] for z in signature)
            if a&inner[i] or b&inner[(i+1)%7]:
                continue
            for j,prev in enumerate(masks):
                if not prev&d:
                    T[j,idx[c]] += 1
        prod = prod@T
    # From a fixed start state there are at most 120**7 extensions.
    assert 10*120**7 < 2**63
    return int(np.trace(prod))

@lru_cache(None)
def score(signature):
    canonical = min(tuple(f[x] for x in signature) for f in perms)
    return closed(canonical)

def templates(H):
    u,v = min(tuple(sorted(e)) for e in H.edges)
    t = {u:3,v:12}
    def gen():
        if len(t)==len(H):
            yield dict(t)
            return
        choices = []
        for a in H:
            if a not in t:
                avail = [m for m in masks if all(not m&t[b] for b in H[a] if b in t)]
                choices.append((len(avail),-H.degree(a),a,avail))
        _,_,a,avail = min(choices)
        for m in avail:
            t[a] = m
            yield from gen()
            del t[a]
    yield from gen()

print("rim",rim,"inner",inner)
for name,H,ports in jobs:
    remaining = set(ports)
    best = None
    cover = []
    examined = 0
    for t in templates(H):
        examined += 1
        assert all(m.bit_count()==2 for m in t.values())
        assert all(not t[u]&t[v] for u,v in H.edges)
        s = {p:score(tuple(t[v] for v in p)) for p in ports}
        good = {p for p in ports if s[p]}
        if best is None or len(good)>best[0]:
            best = len(good),t,s
        if good&remaining:
            cover.append(([t[v] for v in sorted(H)],len(good&remaining)))
            remaining -= good
        if len(good)==len(ports) or examined>=2000:
            break
    if best is None:
        print(name,"no two-of-five patch template")
        continue
    size,t,s = best
    print(name,"first port tuple",ports[0],"template in sorted vertex order",
          [t[v] for v in sorted(H)],"positive traces",size,"of",len(ports),
          "min/max",min(s.values()),max(s.values()),"templates examined",examined)
    if size<len(ports):
        print("combined cover",cover,"uncovered assignments",sorted(remaining))
```
