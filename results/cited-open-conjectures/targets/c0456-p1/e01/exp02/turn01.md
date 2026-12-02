```python
from itertools import combinations, product
from collections import Counter
from math import comb
import networkx as nx
from pysat.solvers import Solver

V = range(26)
ALL = (1 << 26) - 1

def host(word):
    g = nx.Graph()
    def v(r, i):
        return 6*r + i % 6
    for r in range(4):
        for i in range(6):
            g.add_edge(v(r,i), v(r,i+1))
    for i in range(6):
        g.add_edge(24, v(0,i))
        g.add_edge(25, v(3,i))
    for r, s in enumerate(word):
        for i in range(6):
            g.add_edge(v(r,i), v(r+1,i))
            forward = s == 'U' or (s == 'A' and i%2 == 0) or (s == 'B' and i%2 == 1)
            if forward:
                g.add_edge(v(r,i), v(r+1,i+1))
            else:
                g.add_edge(v(r,i+1), v(r+1,i))
    assert len(g) == 26 and g.number_of_edges() == 72
    return g

def vertices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def independent(adj, k, p=ALL, m=0):
    if not k:
        yield m
        return
    while p.bit_count() >= k:
        b = p & -p
        p ^= b
        yield from independent(adj, k-1, p & ~adj[b.bit_length()-1], m | b)

def search(word, g):
    edges = sorted(tuple(sorted(e)) for e in g.edges())
    eid = {e:i for i,e in enumerate(edges, 1)}
    def x(v,w):
        return eid[min(v,w), max(v,w)]
    adj = [sum(1 << u for u in g[v]) for v in V]
    def cut(m):
        return tuple(x(u,v) for u,v in combinations(vertices(m), 2) if adj[u] & (1 << v))

    s = next(independent(adj, 9), None)
    if s is not None:
        print(word, "HOST already has independent nine-set", list(vertices(s)), flush=True)
        return

    c4 = set()
    for u,v in combinations(V, 2):
        for a,b in combinations(vertices(adj[u] & adj[v]), 2):
            c4.add(tuple(sorted((x(u,a), x(v,a), x(u,b), x(v,b)))))
    assert c4

    # Seed with all nine-sets spanning at most three host edges.
    cuts = set()
    def seeds(start, k, mask, budget):
        if not k:
            cuts.add(cut(mask))
            return
        for v in range(start, 27-k):
            cost = (adj[v] & mask).bit_count()
            if cost <= budget:
                seeds(v+1, k-1, mask | (1 << v), budget-cost)
    seeds(0, 9, 0, 3)
    print(word, "C4s", len(c4), "distinct seed clauses by length",
          sorted(Counter(map(len, cuts)).items()), flush=True)

    with Solver(name='g3') as sat:
        for c in sorted(c4):
            sat.add_clause([-i for i in c])
        for c in sorted(cuts, key=lambda a:(len(a),a)):
            sat.add_clause(c)
        if not sat.solve():
            print(word, "UNSAT even without either degree restriction", flush=True)
            return

        selectors = [73+v for v in V]
        sat.add_clause(selectors)
        for v in V:
            inc = [x(v,u) for u in sorted(g[v])]
            for c in combinations(inc, len(inc)-2):
                sat.add_clause(c)
            z = selectors[v]
            for c in combinations(inc, 4):
                sat.add_clause([-z] + [-i for i in c])
            for a,b in combinations(sorted(g[v]), 2):
                if g.has_edge(a,b):
                    sat.add_clause([-z, -x(v,a), -x(v,b), -x(a,b)])

        rounds = 0
        while sat.solve():
            pos = {i for i in sat.get_model() if i > 0}
            kept = [e for i,e in enumerate(edges, 1) if i in pos]
            h = [0]*26
            for u,v in kept:
                h[u] |= 1 << v
                h[v] |= 1 << u
            new = {cut(m) for m in independent(h, 9)}
            if new:
                assert new.isdisjoint(cuts)
                for c in sorted(new, key=lambda a:(len(a),a)):
                    sat.add_clause(c)
                cuts.update(new)
                rounds += 1
                continue

            # Independent verification from the retained edge list.
            assert nx.check_planarity(g)[0] and min(m.bit_count() for m in h) >= 3
            assert all((h[u] & h[v]).bit_count() <= 1 for u,v in combinations(V,2))
            centers = [v for v in V if h[v].bit_count() == 3 and
                       all(not (h[u] & h[v]) for u in vertices(h[v]))]
            assert centers
            eight = list(vertices(next(independent(h, 8))))
            checked = n9 = 0
            for S in combinations(V, 9):
                checked += 1
                m = 0
                for v in S:
                    if h[v] & m:
                        break
                    m |= 1 << v
                else:
                    n9 += 1
            assert checked == comb(26,9) and n9 == 0
            print("COUNTEREXAMPLE", word, "edges", kept, "centers", centers,
                  "independent eight", eight, "independent nines", n9, "of", checked,
                  flush=True)
            return True
        print(word, "UNSAT with degree restrictions; refinement rounds", rounds,
              "total distinct nine-set clauses", len(cuts), flush=True)

classes = []
for letters in product("UDAB", repeat=3):
    w = ''.join(letters)
    g = host(w)
    sig = sorted(d for _,d in g.degree())
    for rep, h, ds, members in classes:
        if sig == ds and nx.is_isomorphic(g,h):
            members.append(w)
            break
    else:
        classes.append((w,g,sig,[w]))

print("64 labeled belt choices; exact isomorphism classes:",
      [(w,len(ms)) for w,_,_,ms in classes], flush=True)
for w,g,_,ms in classes:
    if search(w,g):
        break
else:
    print("All 64 labeled hosts excluded.", flush=True)
```
