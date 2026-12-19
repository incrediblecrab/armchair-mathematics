```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import networkx as nx
import pickle, tempfile, os

G = nx.from_graph6_bytes(b"KHaKAD@CH_`o")
edges = sorted(tuple(sorted(e)) for e in G.edges())
n = len(edges)
assert n == 18 and all(d == 3 for _, d in G.degree())
V = range(n)
F = (1 << n) - 1
rows = tuple(sum(1 << j for j in V if i != j and set(edges[i]) & set(edges[j]))
             for i in V)
assert all(r.bit_count() == 4 for r in rows) and len(set(rows)) == n
swaps = [(i,j) for i,j in combinations(V,2) if not rows[i] >> j & 1]
assert len(swaps) == 117

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

deletions = [sum(1 << i for i in s) for t in range(4) for s in combinations(V,t)]
assert len(deletions) == 988
alive = [sum(1 << j for j,s in enumerate(deletions) if not s >> i & 1) for i in V]

def eligibility(C):
    # Bit j records reachability in C minus deletion set j, including length zero.
    R = [[alive[u] & alive[v] if u == v or C[u] >> v & 1 else 0
          for v in V] for u in V]
    for k in V:
        K = R[k]
        for u in V:
            p = R[u][k]
            if p and u != k:
                R[u] = [a | (p & b) for a,b in zip(R[u],K)]
    E = tuple(sum(1 << v for v in V if alive[u] & alive[v] & ~R[u][v]) for u in V)
    assert all(not (E[u] & (C[u] | (1 << u))) for u in V)
    return E

def matching_count(E):
    back = [sum(1 << u for u in V if E[u] >> v & 1) for v in V]
    adj = [a | b for a,b in zip(E, back)]
    @lru_cache(None)
    def cnt(m):
        if not m:
            return 1
        u = min(bits(m), key=lambda x: (adj[x] & m).bit_count())
        rest = m ^ (1 << u)
        return sum((((E[u] >> v) & 1) + ((back[u] >> v) & 1)) * cnt(rest ^ (1 << v))
                   for v in bits(rest & adj[u]))
    return cnt(F)

edge_id = {e:i for i,e in enumerate(edges)}
autos = [tuple(edge_id[tuple(sorted((p[u],p[v])))] for u,v in edges)
         for p in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
def orbit(ss):
    return {tuple(sorted(tuple(sorted((p[a],p[b]))) for a,b in ss)) for p in autos}
def base(ss):
    perm = list(V)
    for i,j in ss:
        perm[i],perm[j] = perm[j],perm[i]
    return tuple(sum(1 << perm[j] for j in bits(r)) for r in rows)

path = tempfile.mkdtemp(prefix="line4-swap-")
records = []
print("edge labels", edges, "automorphisms", len(autos), flush=True)
for t in (1,2):
    todo = ({(s,) for s in swaps} if t == 1 else
            {(s,z) for s,z in combinations(swaps,2) if len(set(s+z)) == 4})
    total = len(todo)
    stats = Counter()
    sizehist = Counter()
    eligible_hist = Counter()
    samples = []
    while todo:
        ss = min(todo)
        orb = orbit(ss)
        assert orb <= todo
        todo -= orb
        w = len(orb)
        C = base(ss)
        E = eligibility(C)
        pm = matching_count(E)
        records.append((ss,w,C,E,pm))
        stats["orbits"] += 1
        stats["bases"] += w
        eligible_hist[sum(r.bit_count() for r in E)] += w
        if pm:
            stats["PM_orbits"] += 1
            stats["PM_bases"] += w
            stats["oriented_PM_total"] += w*pm
            sizehist[9] += w
            samples.append((pm,ss,w))
        else:
            H = nx.Graph()
            H.add_nodes_from(V)
            H.add_edges_from((u,v) for u in V for v in bits(E[u]))
            sizehist[len(nx.max_weight_matching(H,maxcardinality=True))] += w
    assert stats["bases"] == total
    print("swaps", t, dict(stats), "maximum eligible matching size:base count",
          sorted(sizehist.items()), "eligible ordered-pair range", (min(eligible_hist),max(eligible_hist)),
          "smallest positive PM counts (count,rep,multiplicity)", sorted(samples)[:5],
          flush=True)
with open(os.path.join(path,"screen.pkl"),"wb") as f:
    pickle.dump((edges,rows,records),f)
print("screen file",os.path.join(path,"screen.pkl"))
```
