```python
from itertools import combinations, permutations, product
from collections import Counter
from hashlib import sha256
from time import monotonic
import networkx as nx
from pysat.solvers import Minisat22

def main():
    start = monotonic()
    P = list(combinations(range(5), 2))
    R = [P.index(p) for p in [(2,3), (2,4), (3,4), (0,2)]]
    W = [(u,v) for u,v in combinations(range(10), 2)
         if set(P[u]).isdisjoint(P[v])]
    N = [sorted(v if u == a else u for u,v in W if a in (u,v))
         for a in range(10)]
    wi = lambda a,b: W.index(tuple(sorted((a,b))))
    F = {(0,7),(1,12),(2,5),(3,6),(4,8),(9,13),(10,14),(11,15)}
    for cycle in [list(range(7)), list(range(7,16))]:
        F.update(tuple(sorted((u,v))) for u,v in zip(cycle, cycle[1:]+cycle[:1]))
    F = sorted(F)
    opts = [(d,p) for d in (4,12)
            for p in permutations(sorted(v if u == d else u
                                         for u,v in F if d in (u,v)))]
    assert len(W) == 15 and len(F) == 24 and len(opts) == 12
    inner = [[e for e in F if d not in e] for d,p in opts]
    assert all(len(es) == 21 and nx.is_connected(nx.Graph(es)) for es in inner)

    # Seek a shared witness table. Nothing prescribes the color of any edge.
    # A model supplies a full coloring for every choice; failure to find a
    # shared table would NOT establish failure for any individual graph.
    clauses = []
    next_edge = len(W)
    def x(e,c):
        return 6*e+c+1
    def conflict(e,f,colors):
        assert e != f
        clauses.extend([[-x(e,c),-x(f,c)] for c in colors])
    def star(es):
        for e,f in combinations(es,2):
            conflict(e,f,range(6))
    def across(left,right):
        for e in left:
            for f in right:
                conflict(e,f,range(2,6))

    sides, ids = {}, {}
    for a in range(10):
        wires = [wi(a,b) for b in N[a]]
        if a not in R:
            star(wires)
            for w in wires:
                sides[a,w] = set(wires)-{w}
            continue
        i = R.index(a)
        for w in wires:
            sides[a,w] = set()
        for k,(d,p) in enumerate(opts):
            inc = [[] for _ in range(16)]
            local = ids[i,k] = list(range(next_edge, next_edge+21))
            next_edge += 21
            for (u,v),e in zip(inner[k],local):
                inc[u].append(e)
                inc[v].append(e)
            for t,w in zip(p,wires):
                sides[a,w].update(inc[t])
                inc[t].append(w)
            for v in range(16):
                if v != d:
                    assert len(inc[v]) == 3
                    star(inc[v])
            for (u,v),e in zip(inner[k],local):
                across(set(inc[u])-{e}, set(inc[v])-{e})
    for w,(a,b) in enumerate(W):
        across(sorted(sides[a,w]), sorted(sides[b,w]))
    for e in range(next_edge):
        lits = [x(e,c) for c in range(6)]
        clauses.append(lits)
        clauses.extend([[-a,-b] for a,b in combinations(lits,2)])

    with Minisat22(bootstrap_with=clauses) as s:
        s.conf_budget(180000)
        result = s.solve_limited()
        print("shared-table SAT:", result, "conflicts:", s.accum_stats()["conflicts"],
              "seconds:", round(monotonic()-start,2), flush=True)
        if result is not True:
            print("No conclusion on individual graphs; use unrestricted per-graph solves.")
            return
        positive = {l for l in s.get_model() if l > 0}
    col = [next(c for c in range(6) if x(e,c) in positive) for e in range(next_edge)]
    wirecols = col[:15]
    words = {(i,k): [col[e] for e in ids[i,k]] for i in range(4) for k in range(12)}
    digits = lambda cs: ''.join(map(str,cs))
    print("wire word:", digits(wirecols))
    for i in range(4):
        print("fragment", P[R[i]], "words in option order:",
              ' '.join(digits(words[i,k]) for k in range(12)))

    # Rebuild each actual graph with no duplicate copies of a fragment.
    # Check matching directly at vertices. For each actual edge uv, the
    # strong colors at u and v other than uv's own color must be disjoint:
    # this checks all length-two paths in the full line graph.
    def endpoint(a,b,ks):
        if a not in R:
            return a
        i = R.index(a)
        return 10+16*i+opts[ks[i]][1][N[a].index(b)]

    internal = {(i,k): [(10+16*i+u,10+16*i+v,c)
                         for (u,v),c in zip(inner[k],words[i,k])]
                for i in range(4) for k in range(12)}
    by_deletions, sizes = Counter(), Counter()
    digest = sha256()
    for ks in product(range(12), repeat=4):
        edges = [(endpoint(a,b,ks),endpoint(b,a,ks),c)
                 for (a,b),c in zip(W,wirecols)]
        for i,k in enumerate(ks):
            edges.extend(internal[i,k])
        assert len(edges) == len({(min(u,v),max(u,v)) for u,v,c in edges}) == 99
        masks = [0]*74
        for u,v,c in edges:
            bit = 1 << c
            assert u != v and not (bit & (masks[u] | masks[v]))
            masks[u] |= bit
            masks[v] |= bit
        assert sum(bool(m) for m in masks) == 66
        assert all(m.bit_count() == 3 for m in masks if m)
        for u,v,c in edges:
            assert not (masks[u] & masks[v] & 0b111100 & ~(1 << c))
        colors = bytes(c for u,v,c in edges)
        digest.update(colors)
        sizes[colors.count(0)+colors.count(1)] += 1
        by_deletions[tuple(opts[k][0] for k in ks)] += 1
        if ks == (0,0,0,0):
            G = nx.Graph([(u,v) for u,v,c in edges])
            L = nx.line_graph(G)
            ec = {tuple(sorted((u,v))):c for u,v,c in edges}
            mins = [min((nx.shortest_path_length(L,e,f)
                         for e,f in combinations([e for e in L if ec[tuple(sorted(e))]==c],2)),
                        default=float('inf')) for c in range(6)]
            print("all-zero option example word:", digits(colors),
                  "class minimum line-graph distances:", mins)
    assert len(by_deletions) == 16 and set(by_deletions.values()) == {1296}
    print("verified:", sum(by_deletions.values()), "deletion patterns:", len(by_deletions),
          "per pattern:", 1296, "ordinary-edge totals:", sorted(sizes.items()))
    print("sha256 of concatenated verified 99-byte colorings:", digest.hexdigest())
    print("elapsed seconds:", round(monotonic()-start,2))

main()
```
