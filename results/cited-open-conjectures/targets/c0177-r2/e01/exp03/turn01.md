```python
from collections import Counter
from itertools import combinations, product
import networkx as nx
from pysat.solvers import Minisat22

labels = list(combinations(range(1, 6), 2))
E = [(u, v) for u, v in combinations(range(10), 2)
     if set(labels[u]).isdisjoint(labels[v])]
B = nx.Graph()
B.add_edges_from(E)
T = {tuple(sorted(e)) for e in nx.bfs_edges(B, 0, sort_neighbors=sorted)}
F = [e for e in E if e not in T]
assert len(T) == 9 and len(F) == 6

pent = []
def paths(path):
    if len(path) == 5:
        if B.has_edge(path[-1], path[0]) and path[1] < path[-1]:
            pent.append(tuple(path))
        return
    for v in B[path[-1]]:
        if v > path[0] and v not in path:
            paths(path + [v])
for u in range(10):
    paths([u])
assert len(pent) == 12

def volt(a):
    s = dict.fromkeys(E, 0)
    s.update(zip(F, a))
    s.update({(v, u): -z for (u, v), z in list(s.items())})
    return s

walks = [list(zip(c, c[1:] + c[:1])) for c in pent]
def surviving(p, a):
    s = volt(a)
    return sum(sum(s[e] for e in w) % p == 0 for w in walks)

def instance(p, a):
    s = volt(a)
    G = nx.Graph()
    G.add_nodes_from(range(10*p))
    for u, v in E:
        for i in range(p):
            G.add_edge(p*u+i, p*v+(i+s[u,v]) % p)
    assert nx.is_connected(G) and all(d == 3 for _, d in G.degree())
    assert nx.number_of_selfloops(G) == 0 and not list(nx.bridges(G))
    cycles = []
    for w in walks:
        net = sum(s[e] for e in w) % p
        copies, laps = (p, 1) if net == 0 else (1, p)
        if laps % 2 == 0:
            continue
        for start in range(copies):
            i, c = start, []
            for u, v in w * laps:
                c.append(p*u+i)
                i = (i+s[u,v]) % p
            assert i == start
            cycles.append(c)
    return G, cycles

def check_cycle(G, c):
    assert len(c) >= 3 and len(c) % 2 and len(set(c)) == len(c)
    assert all(G.has_edge(u, v) for u, v in zip(c, c[1:] + c[:1]))

def solve(p, a):
    G, initial = instance(p, a)
    n = len(G)
    D = dict(nx.all_pairs_shortest_path_length(G))
    clauses = [[-(v+1), -(n+v+1)] for v in G]
    for u, v in combinations(G, 2):
        for offset, k in [(0, 2), (n, 3)]:
            if D[u][v] <= k:
                clauses.append([-(offset+u+1), -(offset+v+1)])
    cycles = []
    with Minisat22(bootstrap_with=clauses) as sat:
        def add(c):
            check_cycle(G, c)
            sat.add_clause([off+v+1 for off in (0, n) for v in c])
            cycles.append(c)
        for c in initial:
            add(c)
        while sat.solve():
            model = set(sat.get_model())
            P = {v for v in G if v+1 in model}
            Q = {v for v in G if n+v+1 in model}
            assert P.isdisjoint(Q)
            R = G.subgraph(set(G) - P - Q)
            odd = [c for c in nx.cycle_basis(R) if len(c) % 2]
            if odd:
                for c in odd:
                    add(c)
                continue
            sides = nx.algorithms.bipartite.color(R)
            col = [2 if v in P else 3 if v in Q else sides[v] for v in range(n)]
            # Verify the explicit partition using distances in the original lift.
            for u, v in combinations(range(n), 2):
                if col[u] == col[v]:
                    assert D[u][v] > (1, 1, 2, 3)[col[u]]
            return ''.join(map(str, col)), len(cycles)-len(initial), None

    # Independent exhaustive refutation: every packing extends to a maximal
    # one. Even allowing overlap, every maximal pair must miss a listed cycle.
    def missed_masks(k):
        H = nx.Graph()
        H.add_nodes_from(G)
        H.add_edges_from((u, v) for u, v in combinations(G, 2) if D[u][v] > k)
        return [sum(1 << j for j, c in enumerate(cycles) if set(K).isdisjoint(c))
                for K in nx.find_cliques(H)]
    M, N = missed_masks(2), missed_masks(3)
    least = min((m & b).bit_count() for m in M for b in N)
    assert least > 0
    return None, len(cycles)-len(initial), (len(M), len(N), least, cycles)

print("Base order:", labels, "oriented non-tree edges:", F)
control, _, ref = solve(1, (0,)*6)
assert control is None
print("Petersen control: maximal packing counts and minimum missed cycles:", ref[:3])
for p in (2, 3):
    jobs = [(surviving(p, a), a) for a in product(range(p), repeat=6) if any(a)]
    jobs.sort(key=lambda t: (-t[0], t[1]))
    hist = Counter()
    needed_extra = 0
    max_extra = 0
    for h, a in jobs:
        col, extra, ref = solve(p, a)
        if col is None:
            print("COUNTEREXAMPLE p, shifts, surviving base pentagons:", p, a, h)
            print("Maximal 2-packings, maximal 3-packings, minimum clauses missed:",
                  ref[:3])
            print("Checked odd cycles (vertex id = p*base_index + sheet):", ref[3])
            break
        if not hist:
            print("Maximum-pentagon example: p, shifts, lifted pentagons, colouring:",
                  p, a, p*h, col)
        hist[p*h] += 1
        needed_extra += (extra > 0)
        max_extra = max(max_extra, extra)
    else:
        assert sum(hist.values()) == p**6-1
        print("p =", p, "verified colourings =", sum(hist.values()),
              "histogram {lifted pentagons: assignments} =", dict(sorted(hist.items())),
              "needed residual clauses =", needed_extra, "max added =", max_extra)
        continue
    break
```
