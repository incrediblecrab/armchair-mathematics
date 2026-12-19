```python
from collections import Counter, deque
from itertools import product
from functools import lru_cache
import networkx as nx

E = [(0,1),(0,2),(0,3),(1,3),(1,2),(2,4),(3,5),(4,6),(4,7),
     (5,8),(5,9),(6,9),(6,10),(7,11),(7,8),(8,11),(9,10),(10,11)]
L = (9,1,1,1,1,3,1,1,1,1,1,3,7,1,3,7,1,1)
M = {0,5,12,15}
G = nx.Graph()
paths = []
nextv = 12
for (u,v),h in zip(E,L):
    path = [u,*range(nextv,nextv+h-1),v]
    nextv += h-1
    nx.add_path(G,path)
    paths.append(path)
assert nextv==38 and nx.check_planarity(G)[0]
assert G.number_of_edges()==sum(L)

# Recover a plane rotation with all eight perimeters 11 and M dual-perfect.
index = {frozenset(e):i for i,e in enumerate(E)}
nbr = [[v for v in range(12) if frozenset((u,v)) in index] for u in range(12)]
for signs in product((1,-1),repeat=11):
    turn = (1,)+signs
    used,F = set(),[]
    for a in range(12):
        for b in nbr[a]:
            if (a,b) in used:
                continue
            u,v = a,b
            row = []
            while (u,v) not in used:
                used.add((u,v))
                row.append(index[frozenset((u,v))])
                u,v = v,nbr[v][(nbr[v].index(u)+turn[v])%3]
            F.append(row)
    if len(F)==8 and all(sum(L[e] for e in f)==11 and len(set(f)&M)==1 for f in F):
        break
else:
    raise AssertionError("no required embedding")
print("faces (0-based edge indices):",F)

def odd_girth(H):
    best = None
    for s in H:
        q = deque([(s,0)])
        dist = {(s,0):0}
        while q:
            u,p = q.popleft()
            if (u,p)==(s,1):
                best = dist[u,p] if best is None else min(best,dist[u,p])
                break
            for v in H[u]:
                st = v,1-p
                if st not in dist:
                    dist[st] = dist[u,p]+1
                    q.append(st)
    return best

hist = Counter(map(len,nx.find_cliques(nx.complement(G))))
assert max(hist)==17 and odd_girth(G)==11
print("odd girth, vertices, edges, maximal independent set size histogram:",
      11,G.number_of_nodes(),G.number_of_edges(),sorted(hist.items()))

# Find a directly checkable coloring by 17 consecutive residues mod 38.
# On an ordinary edge their start difference must be in [17,21].
p,b = 38,17
inc = [[] for _ in range(12)]
walk = [{0:()}]
for h in range(1,max(L)+1):
    w = {}
    for d,seq in walk[-1].items():
        for step in range(b,p-b+1):
            w.setdefault((d+step)%p,seq+(step,))
    walk.append(w)
for (u,v),h in zip(E,L):
    inc[u].append((v,h))
    inc[v].append((u,h))
allow = {(h,x):sum(1<<((x+d)%p) for d in walk[h]) for h in set(L) for x in range(p)}

def solve(dom):
    dom = dom.copy()
    todo = deque(range(12))
    while todo:
        u = todo.popleft()
        for v,h in inc[u]:
            d = dom[u]
            take = 0
            while d:
                a = d & -d
                take |= allow[h,a.bit_length()-1]
                d ^= a
            val = dom[v]&take
            if not val:
                return None
            if val!=dom[v]:
                dom[v] = val
                todo.append(v)
    options = [(v.bit_count(),u) for u,v in enumerate(dom) if v.bit_count()>1]
    if not options:
        return [v.bit_length()-1 for v in dom]
    _,u = min(options)
    d = dom[u]
    while d:
        a = d & -d
        d ^= a
        rest = dom.copy()
        rest[u] = a
        ans = solve(rest)
        if ans is not None:
            return ans
    return None

starts = solve([1]+[(1<<p)-1]*11)
if starts is not None:
    palette = dict(enumerate(starts))
    for (u,v),h,path in zip(E,L,paths):
        cur = starts[u]
        for z,step in zip(path[1:],walk[h][(starts[v]-starts[u])%p]):
            cur = (cur+step)%p
            assert z not in palette or palette[z]==cur
            palette[z] = cur
    colors = {v:{(x+j)%p for j in range(b)} for v,x in palette.items()}
    assert set(colors)==set(G) and all(len(s)==b for s in colors.values())
    assert all(colors[u].isdisjoint(colors[v]) for u,v in G.edges)
    print("verified (38:17) cyclic interval starts in expanded vertex order:",
          [palette[i] for i in range(nextv)])
    print("exact uniform bound attained; kW-(2k+1)A =",4*38-9*17)
else:
    print("No cyclic interval coloring; unrestricted rational LP optimum from preceding run still applies.")
```
