```python
from itertools import combinations, product
from collections import Counter
import networkx as nx

# Base labels 0..3 = u0..u3, 4..7 = w0..w3. Lifted label = 3*base + sheet.
U = [(a,b) for a in range(4) for b in range(4) if a != b and (a,b) != (1,0)]
W = [(a,b) for a in range(4,8) for b in range(4,8) if a != b and (a,b) != (4,5)]
cross = [(4,0), (0,5), (2,5), (1,6), (1,7), (3,4)]
base = U + W + cross

def bank_options(bank, entrance):
    ans = []
    for a,b in combinations(bank, 2):
        k = 1 if entrance else 0
        fixed = 0 if entrance else 4
        if len({fixed, a[k], b[k]}) != 3:
            continue
        for s,t in product((1,-1), repeat=2):
            if a[1-k] == b[1-k] and s == t:
                continue
            ans.append(((a,s),(b,t)))
    return ans

us, ws = bank_options(U, True), bank_options(W, False)
assert len(us) == len(ws) == 96
us = [p for p in us if p[0][1] == 1]  # conjugation by (01) reverses all shifts
assert len(us)*len(ws)*len(cross) == 27648

def edges(p,q,swap):
    shifts = dict(p+q)
    arcs = []
    for a,b in base:
        perm = (1,0,2) if (a,b) == swap else tuple((i+shifts.get((a,b),0))%3 for i in range(3))
        arcs.extend((3*a+i,3*b+j) for i,j in enumerate(perm))
    return arcs

V = range(24)
sets = [()] + [(v,) for v in V] + list(combinations(V,2))
assert len(sets) == 301
full = (1 << len(sets))-1
live = [sum(1 << j for j,S in enumerate(sets) if v not in S) for v in V]
roots = [0]*24
left = full
for v in V:
    roots[v] = left & live[v]
    left &= ~live[v]
assert left == 0

def padded(rows):
    assert all(len(r) in (3,4) for r in rows)
    return [tuple(r if len(r)==4 else r+[r[-1]]) for r in rows]

# Bit j tracks reachability in the graph with precisely sets[j] deleted.
def closure(pred, seed, target=-1, goal=0):
    r = seed.copy()
    while True:
        old = r.copy()
        for v,(a,b,c,d) in enumerate(pred):
            if r[v] != live[v]:
                r[v] |= live[v] & (r[a] | r[b] | r[c] | r[d])
        if (target >= 0 and r[target] == goal) or r == live or r == old:
            return r

hist = [Counter() for _ in cross]
best, exemplar = -1, None
for ui,p in enumerate(us,1):
    for q in ws:
        for j,swap in enumerate(cross):
            arcs = edges(p,q,swap)
            incoming, outgoing = [[] for _ in V], [[] for _ in V]
            for a,b in arcs:
                outgoing[a].append(b)
                incoming[b].append(a)
            pred = padded(incoming)
            if closure(pred,roots) != live or closure(padded(outgoing),roots) != live:
                continue
            score = 0
            for x,y in arcs[-15:]:
                original = pred[y]
                other = tuple(v for v in original if v != x)
                assert len(other) == 3
                pred[y] = other + (other[-1],)
                seed = [0]*24
                goal = seed[x] = live[x] & live[y]
                score += closure(pred,seed,y,goal)[y] != goal
                pred[y] = original
            hist[j][score] += 1
            if score > best:
                best, exemplar = score, (p,q,swap)
    if ui % 12 == 0:
        print("U options finished", ui, "of", len(us), "best so far", best, flush=True)

total = sum(hist, Counter())
print("passing representatives", sum(total.values()), "passing labeled assignments", 2*sum(total.values()))
print("representative histogram: blocked individual heavy arcs -> frequency", sorted(total.items()))
print("by (01) location", [(a,sorted(h.items())) for a,h in zip(cross,hist)])
print("maximum", best, "first maximizing parameters", exemplar)

if exemplar is not None:
    arcs = edges(*exemplar)
    G = nx.DiGraph(arcs)
    deg = Counter((G.in_degree(v),G.out_degree(v)) for v in V)
    intact = sum(nx.is_strongly_connected(G.subgraph(set(V).difference(S))) for S in sets)
    assert deg == {(3,4):12, (4,3):12} and intact == 301 and G.number_of_edges() == 84

    def reaches(x,y,S):
        seen, stack = {x}, [x]
        while stack:
            for v in G[stack.pop()]:
                if v == y:
                    return True
                if v not in S and v not in seen:
                    seen.add(v)
                    stack.append(v)
        return False

    blockers, bypass = {}, None
    for x,y in arcs:
        G.remove_edge(x,y)
        S = next((S for S in sets if x not in S and y not in S and not reaches(x,y,S)), None)
        if S is not None:
            blockers[x,y] = S
        elif bypass is None:
            paths = list(nx.node_disjoint_paths(G,x,y,cutoff=3))
            interiors = [v for path in paths for v in path[1:-1]]
            assert len(paths) == 3 and len(interiors) == len(set(interiors))
            assert all(G.has_edge(a,b) for path in paths for a,b in zip(path,path[1:]))
            bypass = ((x,y), paths)
        G.add_edge(x,y)
    assert len(blockers) == 69+best and sum(e in blockers for e in arcs[-15:]) == best
    print("independent audit: (in,out) counts", dict(deg), "intact passes", intact, "critical arcs", len(blockers))
    print("blocked heavy arcs and separators", [(e,blockers[e]) for e in arcs[-15:] if e in blockers])
    if bypass is not None:
        print("removable arc and three replacement paths", bypass)
    else:
        print("all 84 blockers", sorted(blockers.items()))
```
