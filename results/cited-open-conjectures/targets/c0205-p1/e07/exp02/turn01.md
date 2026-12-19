```python
from collections import Counter
from itertools import combinations
from functools import lru_cache
import networkx as nx
import numpy as np

# Caps 0,11 and pentagonal rings 1..5,6..10.
V = tuple(range(12))
G = nx.Graph()
for i in range(5):
    a, b = 1+i, 6+i
    an, bn = 1+(i+1)%5, 6+(i+1)%5
    G.add_edges_from([(0,a), (11,b), (a,an), (b,bn), (a,b), (an,b)])
assert nx.is_isomorphic(G, nx.icosahedral_graph())
def edge(a,b):
    return (min(a,b), max(a,b))
E = {edge(a,b) for a,b in G.edges}
dihedral = [tuple((s+d*i)%12 for i in V) for s in V for d in (1,-1)]
orbits = Counter()

def visit(path, seen):
    if len(path) < 12:
        for v in G[path[-1]]:
            if not (seen >> v) & 1:
                visit(path+(v,), seen | 1<<v)
        return
    if path[-1] not in G[0] or path[1] > path[-1]:
        return
    pos = {v:i for i,v in enumerate(path)}
    cyc = {edge(path[i-1],path[i]) for i in V}
    chords = [edge(pos[a],pos[b]) for a,b in E-cyc]
    # Two cycle-marked icosahedra are isomorphic iff a dihedral map
    # of their cycle positions carries one chord set to the other.
    key = min(tuple(sorted(edge(p[a],p[b]) for a,b in chords)) for p in dihedral)
    orbits[key] += 1

visit((0,), 1)
print("undirected Hamilton cycles, symmetry classes, orbit sizes:",
      sum(orbits.values()), len(orbits), sorted(orbits.values()), flush=True)

M = 1<<18
all_m = np.arange(M, dtype=np.uint32)
pc = np.fromiter((i.bit_count() for i in range(M)), np.uint8, count=M)
pairs = list(combinations(V,2))
total = Counter()
hist = Counter()
weighted_hist = Counter()
heavy_hist = Counter()
best = {}

def census(ch, multiplicity):
    inc = [0]*12
    low = [0]*12
    for i,(a,b) in enumerate(ch):
        inc[a] |= 1<<i
        inc[b] |= 1<<i
        low[a] |= 1<<i
    assert all(t.bit_count()==3 for t in inc)
    # Orientation bit zero means smaller -> larger.
    m = all_m
    for v in V:
        d = pc[(m ^ low[v]) & inc[v]]
        m = m[(d==1) | (d==2)]
    balanced = len(m)

    @lru_cache(None)
    def crossing(X,Y):
        cross = flip = 0
        for i,(a,b) in enumerate(ch):
            if (X>>a)&1 and (Y>>b)&1:
                cross |= 1<<i
                flip |= 1<<i
            elif (X>>b)&1 and (Y>>a)&1:
                cross |= 1<<i
        return cross, flip

    def vm(seq):
        return sum(1<<v for v in seq)

    good = np.ones(len(m), dtype=bool)
    critical = np.zeros(len(m), dtype=np.uint32)
    for i,j in pairs:
        X = vm(V[i+1:j])
        Y = vm(V[:i]+V[j+1:])
        if not X or not Y:
            continue
        cross,flip = crossing(X,Y)
        f = (m ^ flip) & cross
        r = f ^ cross
        good &= (f!=0) & (r!=0)
        for t in (f,r):
            critical |= np.where(pc[t]==1, t, np.uint32(0))
    m, critical = m[good], critical[good]
    strong = len(m)
    total.update({"masks":M, "balanced":balanced, "strong":strong,
                  "labeled_masks":multiplicity*M,
                  "labeled_balanced":multiplicity*balanced,
                  "labeled_strong":multiplicity*strong})
    if not strong:
        return
    rc = 18-pc[critical]
    hi = [pc[(m ^ low[v]) & inc[v]]==2 for v in V]
    heavy_critical = np.zeros(strong, dtype=np.uint8)
    for i,(a,b) in enumerate(ch):
        rev = (m & (1<<i))!=0
        heavy = np.where(rev, hi[b] & ~hi[a], hi[a] & ~hi[b])
        witness = (critical & (1<<i))!=0
        assert np.all(heavy | witness)
        heavy_critical += heavy & witness
    for k,n in enumerate(np.bincount(heavy_critical)):
        if n:
            heavy_hist[k] += int(n)

    @lru_cache(None)
    def absent(cross,flip):
        return ((m ^ flip) & cross)==0

    ry = np.zeros(strong, dtype=np.uint8)
    for u in V:
        for d in (1,-1):
            # Remove the tested cycle edge: the remaining undirected cycle
            # edges form this path from u to the tested head.
            p = tuple((u-d*h)%12 for h in V)
            witness = np.zeros(strong, dtype=bool)
            for i,j in combinations(range(1,11),2):
                A,Q,B = vm(p[:i]), vm(p[i+1:j]), vm(p[j+1:])
                noAB = absent(*crossing(A,B))
                if Q:
                    witness |= noAB & (absent(*crossing(A,Q)) | absent(*crossing(Q,B)))
                else:
                    witness |= noAB
            ry += ~witness
    codes, nums = np.unique(25*rc.astype(int)+ry, return_counts=True)
    for code,n in zip(codes.tolist(),nums.tolist()):
        key = divmod(code,25)
        hist[key] += n
        weighted_hist[key] += multiplicity*n
    for name, score in (("fewest removable total, then chords", (rc.astype(int)+ry)*25+rc),
                        ("fewest removable chords, then cycle arcs", rc.astype(int)*25+ry)):
        i = int(score.argmin())
        item = (int(score[i]), ch, int(m[i]), int(rc[i]), int(ry[i]))
        if name not in best or item < best[name]:
            best[name] = item
    absent.cache_clear()
    crossing.cache_clear()

for ch,mult in sorted(orbits.items()):
    census(ch,mult)

def margins(h):
    chans, totals = Counter(), Counter()
    for (x,y),n in h.items():
        chans[x] += n
        totals[x+y] += n
    return dict(sorted(chans.items())), dict(sorted(totals.items()))

print("totals", dict(total))
print("one cycle per orbit: removable chord histogram, removable total histogram", margins(hist))
print("all labeled cycles: same histograms", margins(weighted_hist))
print("critical HEAVY chord histogram (one cycle per orbit)", dict(sorted(heavy_hist.items())))
print("if all chords critical, histogram of removable cycle arcs",
      {y:n for (x,y),n in sorted(hist.items()) if x==0})
print("best objects", best, flush=True)

def direct(ch,m,rc,ry):
    C = {(v,(v+d)%12) for v in V for d in (-1,1)}
    D = nx.DiGraph()
    D.add_edges_from(C)
    for i,(a,b) in enumerate(ch):
        D.add_edge(*((b,a) if (m>>i)&1 else (a,b)))
    subsets = [()] + [(v,) for v in V] + pairs
    keep = [(S,set(V)-set(S)) for S in subsets]
    passed = sum(nx.is_strongly_connected(D.subgraph(K)) for S,K in keep)
    assert passed==79
    deg = Counter((D.out_degree(v),D.in_degree(v)) for v in V)
    removable, critical_heavy, replacements = [], [], {}
    for u,v in sorted(D.edges()):
        iscycle = (u,v) in C
        heavy = D.out_degree(u)>3 and D.in_degree(v)>3
        D.remove_edge(u,v)
        for S,K in keep:
            if u not in K or v not in K:
                continue
            H = D.subgraph(K)
            if not nx.has_path(H,u,v):
                if heavy:
                    X = sorted({u}|nx.descendants(H,u))
                    critical_heavy.append(((u,v),S,X))
                break
        else:
            assert heavy
            removable.append((u,v))
            if iscycle not in replacements:
                paths = list(nx.node_disjoint_paths(D,u,v))[:3]
                assert len(paths)==3
                replacements[iscycle] = ((u,v),paths)
        D.add_edge(u,v)
    assert (sum(e not in C for e in removable),sum(e in C for e in removable))==(rc,ry)
    print("direct check: mask, strong deletion checks, degree pairs (+,-):", m, passed, dict(deg))
    print("removable chords", [e for e in removable if e not in C],
          "removable cycle arcs", [e for e in removable if e in C])
    print("critical heavy certificates (arc,S,reachable side)", critical_heavy)
    print("replacement triples (False=chord, True=cycle)", replacements)

for args in dict.fromkeys(item[1:] for item in best.values()):
    direct(*args)
```
