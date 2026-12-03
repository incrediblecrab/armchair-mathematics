```python
from itertools import combinations
from collections import Counter
import networkx as nx

# Quotient IDs: A0,...,A3 = 0,...,3; B0,...,B3 = 4,...,7.
# A lifted vertex (v,j) has ID 2*v+j. None denotes a tree sign fixed to zero.
arcs = []
for base, offset in [(0, 0), (4, 3)]:
    for i, (a, b) in enumerate(combinations(range(1, 4), 2)):
        arcs.extend([(base+a, base+b, offset+i), (base+b, base+a, offset+i)])
for i in range(1, 4):
    arcs.extend([(0, i, None), (4+i, 4, None)])
arcs.extend([(2, 6, None), (1, 0, 6), (4, 5, 7), (3, 7, 8)])
heavy = []
for u, v, bit in ([(4, i, 8+i) for i in range(1, 4)] +
                  [(4+i, 0, 11+i) for i in range(1, 4)]):
    heavy.append(len(arcs))
    arcs.append((u, v, bit))

assert len(arcs) == len({(u,v) for u,v,_ in arcs}) == 28
tree = nx.Graph((u,v) for u,v,b in arcs if b is None)
assert len(tree) == 8 and nx.is_tree(tree)
outd = Counter(u for u,_,_ in arcs)
ind = Counter(v for _,v,_ in arcs)
assert [(outd[i],ind[i]) for i in range(8)] == [(3,4)]*4 + [(4,3)]*4
assert heavy == [i for i,(u,v,_) in enumerate(arcs) if outd[u]>3 and ind[v]>3]

# Run the reachability tests for all 32768 masks in parallel. Bit m of a
# vertex's reachable set refers only to the graph with assignment m.
N = 1 << 15
ALL = (1 << N) - 1
ones = []
for b in range(15):
    h = 1 << b
    ones.append((ALL // ((1 << (2*h))-1)) * (((1 << h)-1) << h))

edges = []
for eid,(u,v,b) in enumerate(arcs):
    choices = [(0,ALL)] if b is None else [(0,ALL ^ ones[b]), (1,ones[b])]
    for j in (0,1):
        for s,mask in choices:
            edges.append((2*u+j, 2*v+(j^s), mask, eid, j))

sets = [S for n in range(3) for S in combinations(range(16), n)]
assert len(sets) == 137
def reach(start, domain, steps):
    r = [0]*16
    r[start] = domain
    while True:
        changed = False
        for x,y,mask in steps:
            new = r[y] | (r[x] & mask)
            if new != r[y]:
                r[y] = new
                changed = True
        if not changed:
            return r

strong = ALL
for S in sets:
    live = [v for v in range(16) if v not in S]
    fwd = [(x,y,m) for x,y,m,_,_ in edges if x not in S and y not in S]
    rev = [(y,x,m) for x,y,m in fwd]
    for steps in (fwd, rev):
        r = reach(live[0], ALL, steps)
        for v in live:
            strong &= r[v]

critical = []
for eid in heavy:
    u,v,b = arcs[eid]
    # Remove just the lift with tail (u,0), never its sheet mate.
    remaining = [(x,y,m) for x,y,m,i,j in edges if (i,j) != (eid,0)]
    found = 0
    for S in sets:
        if 2*u in S:
            continue
        r = reach(2*u, strong, [(x,y,m) for x,y,m in remaining
                                if x not in S and y not in S])
        for s,sm in [(0, ALL ^ ones[b]), (1, ones[b])]:
            target = 2*v+s
            if target not in S:
                found |= (strong & sm) & (ALL ^ r[target])
    critical.append(found)

hist = [0]*7
best = -1
bestmask = None
patterns = {}
for p in range(64):
    matching = strong
    for i,c in enumerate(critical):
        matching &= c if (p >> i) & 1 else ALL ^ c
    count = matching.bit_count()
    if not count:
        continue
    score = p.bit_count()
    hist[score] += count
    patterns[p] = count
    first = (matching & -matching).bit_length()-1
    if score > best or (score == best and first < bestmask):
        best,bestmask = score,first
assert sum(hist) == strong.bit_count()
print("masks, strong, not strong:", N, strong.bit_count(), N-strong.bit_count())
print("histogram [0..6 critical orbits]:", hist)
print("orbit frequencies (B0->A1,A2,A3 then B1,B2,B3->A0):",
      [c.bit_count() for c in critical])
print("exact orbit patterns {six-bit mask: count}:", patterns)
print("maximum, least attaining sign mask:", best,bestmask)

# Independent scalar check of the optimum, including explicit separators
# or three internally disjoint bypasses for every heavy representative.
if bestmask is not None:
    G = nx.DiGraph()
    for u,v,b in arcs:
        s = 0 if b is None else (bestmask >> b) & 1
        for j in (0,1):
            G.add_edge(2*u+j, 2*v+(j^s))
    def surviving(H,S):
        return H.subgraph(set(H)-set(S))
    passed = sum(nx.is_strongly_connected(surviving(G,S)) for S in sets)
    assert passed == 137 and G.number_of_edges() == 56
    print("attainer nonzero signs (quotient arcs):",
          [(u,v) for u,v,b in arcs if b is not None and (bestmask >> b)&1])
    print("attainer strong deletion checks:", passed, "/", len(sets))
    for i,eid in enumerate(heavy):
        u,v,b = arcs[eid]
        x,y = 2*u,2*v+((bestmask>>b)&1)
        H = G.copy()
        H.remove_edge(x,y)
        witnesses = []
        for S in sets:
            if x in S or y in S:
                continue
            U = {x} | nx.descendants(surviving(H,S),x)
            if y not in U:
                witnesses.append((S,sorted(U)))
        assert bool(witnesses) == bool((critical[i] >> bestmask)&1)
        if witnesses:
            S,U = witnesses[0]
            W = set(G)-set(S)-set(U)
            assert [(a,b) for a,b in G.edges if a in U and b in W] == [(x,y)]
            print((x,y), "number of separators:",len(witnesses),
                  "first S, reachable shore U:",S,U)
        else:
            paths = list(nx.node_disjoint_paths(H,x,y))[:3]
            assert len(paths) == 3
            interiors = [v for p in paths for v in p[1:-1]]
            assert len(interiors) == len(set(interiors))
            print((x,y), "three bypasses:",paths)
```
