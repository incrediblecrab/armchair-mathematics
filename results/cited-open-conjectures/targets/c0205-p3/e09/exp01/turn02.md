```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import numpy as np

A = [
    (24,96,96,19,13,25,26), (6,5,3,112,98,73,44),
    (20,20,17,98,7,88,44), (6,5,3,97,44,81,26),
    (20,20,18,98,7,73,44), (20,17,17,100,7,73,56),
    (6,5,3,112,44,81,26), (6,5,3,112,44,81,14),
    (10,5,10,7,104,84,49), (20,20,18,98,7,73,38),
    (20,20,17,97,7,81,44), (6,5,3,112,70,11,44),
    (6,5,3,112,13,81,14), (66,68,3,97,44,88,7),
    (6,5,3,112,44,81,22), (6,5,3,112,44,25,14)
]
V = range(7)
F = 127
subs = [tuple(i for i in V if m >> i & 1) for m in range(128)]

def shore(a):
    assert all(not (a[i] >> i & 1) and a[i].bit_count() == 3-(i < 3) for i in V)
    pred = [sum(1 << i for i in V if a[i] >> j & 1) for j in V]
    deficit = [4-m.bit_count() for m in pred]
    assert min(deficit) >= 0 and sum(deficit) == 10
    p = tuple(sorted(V, key=lambda i: (-deficit[i],i)))
    d = tuple(deficit[i] for i in p)
    demand = {}
    for u in range(1,128):
        oo = ii = 0
        for i in subs[u]:
            oo |= a[i]
            ii |= pred[i]
        assert (oo & ~u).bit_count() + (u & 7).bit_count() >= 3
        r = 3-(ii & ~u).bit_count()
        if r > 0:
            s = sum(1 << j for j,i in enumerate(p) if d[j] and u >> i & 1)
            demand[s] = max(demand.get(s,0),r)
    Q = []
    for s,r in sorted(demand.items(),key=lambda z:(z[0].bit_count(),-z[1],z[0])):
        if not any((t & s)==t and k>=r for t,k in Q):
            Q.append((s,r))
    return p,d,tuple(Q)

sh = [shore(a) for a in A]

@lru_cache(None)
def matrices(rows,cols):
    @lru_cache(None)
    def suffix(i,c):
        if i==7:
            return (0,) if not any(c) else ()
        out = []
        avail = [j for j in V if c[j]]
        remaining = sum(v>0 for v in rows[i+1:])
        for js in combinations(avail,rows[i]):
            nc = list(c)
            w = 0
            for j in js:
                nc[j] -= 1
                w |= 1 << (7*i+j)
            if max(nc) <= remaining:
                out.extend(w|v for v in suffix(i+1,tuple(nc)))
        return tuple(out)
    result = np.array(suffix(0,cols),dtype=np.uint64)
    suffix.cache_clear()
    return result

def cut_clauses(Q, opp, xside):
    # A quota r is equivalent to hitting each cut obtained by blocking
    # r-1 opposite vertices. This equivalence still holds in D-e.
    for s,r in Q:
        for blocked in combinations(V,r-1):
            yield sum(1 << (7*i+j if xside else 7*j+i)
                      for i in V if opp[i] and i not in blocked for j in subs[s])

def minimal_cuts(cuts):
    small = []
    for w in sorted(set(cuts),key=lambda w:(w.bit_count(),w)):
        if not any((w&t)==t for t in small):
            small.append(w)
    return small

bp = np.array([i.bit_count() for i in range(256)],dtype=np.uint8)
hist = Counter()
pair_max = Counter()
best = -1
total_margins = 0
maxima = [[-1]*16 for _ in range(16)]
for x,(px,dx,qx) in enumerate(sh):
    for y in range(x,16):
        py,dy,qy = sh[y]
        ms = matrices(dy,dx)
        weight = 1 if x==y else 2  # reversal bijects the swapped ordered pair
        total_margins += weight*len(ms)
        cuts = minimal_cuts([*cut_clauses(qx,dy,True),*cut_clauses(qy,dx,False)])
        ok = np.ones(len(ms),dtype=bool)
        marked = np.zeros(len(ms),dtype=np.uint64)
        for mask in cuts:
            z = ms & np.uint64(mask)
            ok &= z!=0
            singleton = (z & (z-np.uint64(1)))==0
            marked |= np.where(singleton,z,np.uint64(0))
        valid = np.flatnonzero(ok)
        counts = bp[marked[valid].view(np.uint8).reshape(-1,8)].sum(axis=1).astype(int)
        mx = int(counts.max()) if len(valid) else -1
        maxima[x][y] = maxima[y][x] = mx
        pair_max[mx] += weight
        for h,n in enumerate(np.bincount(counts,minlength=11)):
            if n:
                hist[h] += weight*int(n)
        if mx>best:
            best = mx
            idx = valid[np.flatnonzero(counts==mx)[0]]
            w = int(ms[idx])
            best_data = (x,y,tuple(sorted((7+py[i],px[j]) for i in V for j in V
                                          if w >> (7*i+j) & 1)),int(marked[idx]))
assert sum(pair_max.values())==256
print("ordered pairs; completions counted with identity gate matching and fixed labels")
print("matrices with required margins:",total_margins)
print("strong completions by number of individually critical heavy arcs:",sorted(hist.items()))
print("ordered pairs by best heavy score (-1 infeasible):",sorted(pair_max.items()))
print("pair maxima:")
for row in maxima:
    print(*row)

x,y,H,_ = best_data
E = ({(i,j) for i in V for j in subs[A[x][i]]}
     | {(7+j,7+i) for i in V for j in subs[A[y][i]]}
     | {(i,7+i) for i in range(3)} | set(H))
N = range(14)
assert len(E) == 49
deg = [(sum(v==i for u,v in E),sum(u==i for u,v in E)) for i in N]
assert deg == [(4,3)]*7+[(3,4)]*7
deletions = [s for k in range(3) for s in combinations(N,k)]
def failures(edges):
    adj = [0]*14
    rev = [0]*14
    for u,v in edges:
        adj[u] |= 1 << v
        rev[v] |= 1 << u
    for S in deletions:
        live = 16383 ^ sum(1<<i for i in S)
        for a in (adj,rev):
            seen = front = live & -live
            while front:
                b = front & -front
                nxt = live & a[b.bit_length()-1] & ~seen
                front = (front ^ b) | nxt
                seen |= nxt
            if seen!=live:
                yield S
                break

assert not list(failures(E))
witness = {e: next(failures(E-{e}),None) for e in sorted(E)}
assert sum(witness[e] is not None for e in H)==best
assert all(witness[e] is not None for e in E-set(H))
print("best specimen X masks:",A[x],"reversed Y masks:",A[y])
print("gate arcs (0,7),(1,8),(2,9); heavy arcs:",H)
print("direct intact checks passed:",len(deletions),"of",len(deletions))
print("critical arcs directly verified:",sum(s is not None for s in witness.values()),"of",len(E))
print("heavy arc -> first deletion witness, or None after all 106 checks:",
      [(e,witness[e]) for e in H])
if best==10:
    print("full minimality certificate:",sorted(witness.items()))
else:
    import networkx as nx
    e = next(e for e in H if witness[e] is None)
    dig = nx.DiGraph()
    dig.add_nodes_from(N)
    dig.add_edges_from(sorted(E-{e}))
    paths = list(nx.node_disjoint_paths(dig,*e))[:3]
    assert len(paths)==3 and len(set().union(*(set(p[1:-1]) for p in paths)))==sum(len(p)-2 for p in paths)
    print("three replacement paths for",e,":",paths)
```
