```python
from itertools import combinations
from collections import Counter
import networkx as nx

# The log does not specify the original seed's rows. Check a necessary
# base obstruction for EVERY completion of the stated path-forest profile.
V = set(range(14))
A, B = set(range(7)), set(range(7,14))
U, W, S = {7,11,12}, {1,5,6}, {4,13}
EU = {(u,v) for u in U for v in U|S if u != v}
EW = {(u,v) for u in W|S for v in W if u != v}
profiles = Counter()
for c in sorted(U):
    for w in sorted(W):
        pins = (EU-{(c,4)}) | (EW-{(13,w)})
        for rev in (False,True):
            P = {(y,x) for x,y in pins} if rev else pins
            lowout, highout = (B,A) if rev else (A,B)
            L, exc, head, relay = (W,w,13,4) if rev else (U,c,4,13)
            for a in sorted(L-{exc}):
                T = L-{a}
                e = (a,head)
                assert e in P and (a,relay) in P
                assert any((relay,v) in P and (head,v) in P for v in V)
                # Test D-T-e: any tail-to-head separator here would be
                # a cut with no remaining crossing and a on the tail side.
                other = sorted(V-T-{a,head})
                stages = [0]*5
                for m in range(1<<len(other)):
                    R = {a} | {v for i,v in enumerate(other) if m>>i&1}
                    H = V-R-T
                    stages[0] += 1
                    if any(x in R and y in H for x,y in P-{e}):
                        continue
                    stages[1] += 1
                    # External neighbors of R intersect lowout, and external
                    # predecessors of H intersect highout, require disjoint
                    # lowout->highout arcs. There are only three in the base.
                    qneed = (3-len(T & lowout) if R & lowout else 0)
                    qneed += (3-len(T & highout) if H & highout else 0)
                    if qneed > 3:
                        continue
                    stages[2] += 1
                    assert not H & highout
                    J = H-{head}
                    # Every vertex in J needs a heavy predecessor. Only
                    # vertices in T can provide one, with their remaining
                    # outdegree slots after the pins.
                    capacity = sum(4-sum(x==u for x,y in P) for u in T)
                    assert capacity == 1
                    if len(J) > capacity:
                        continue
                    stages[3] += 1
                    # head has indegree four, at most two heavy predecessors,
                    # and all its lowout predecessors must belong to J.
                    if len(J) < 2:
                        continue
                    stages[4] += 1
                profiles[tuple(stages)] += 1
print("universal base-cut stage counts : number of labeled cases",dict(profiles))
assert sum(profiles.values()) == 36 and all(k[-1]==0 for k in profiles)

# Independent scalar verification of a best signing from the joint screen.
rows = [4120,100,521,1044,98,67,42,14352,1601,1412,2316,12432,10369,802]
free = [(0,12),(2,0),(2,3),(3,2),(3,4),(5,0),(6,3),(8,6),(8,9),(8,10),
        (9,2),(9,7),(9,8),(9,10),(10,2),(10,3),(10,8),(10,11),(12,0),(13,8),(13,9)]
mask = 278656
flips = {p for i,p in enumerate(free) if mask>>i&1}
G = nx.DiGraph()
for u,row in enumerate(rows):
    for v in V:
        if row>>v&1:
            for i in (0,1):
                G.add_edge(u+14*i,v+14*(i^int((u,v) in flips)))
ds = [set(d) for n in range(3) for d in combinations(range(28),n)]
N = set(G)
assert all(nx.is_strongly_connected(G.subgraph(N-d)) for d in ds)
print("mask, flips, connectivity checks, (out,in) degrees:",
      mask,sorted(flips),len(ds),dict(Counter((G.out_degree(v),G.in_degree(v)) for v in G)))
crit = {}
bypasses = {}
for x,y in sorted(G.edges()):
    D = G.copy()
    D.remove_edge(x,y)
    sep = next((sorted(d) for d in ds if x not in d and y not in d and
                not nx.has_path(D.subgraph(N-d),x,y)),None)
    crit[x,y] = sep
    if x < 14 and sep is None:
        paths = list(nx.node_disjoint_paths(D,x,y))[:3]
        assert len(paths)==3 and all(not set(p[1:-1]) & set(q[1:-1])
                                     for p,q in combinations(paths,2))
        bypasses[x,y] = paths
print("critical arcs / total:",sum(d is not None for d in crit.values()),len(crit))
print("heavy critical representatives, actual lift endpoints:",
      {e:d for e,d in crit.items() if e[0]<14 and G.out_degree(e[0])>3 and
       G.in_degree(e[1])>3 and d is not None})
print("three explicit bypasses of 7->4:",bypasses[7,4])
```
