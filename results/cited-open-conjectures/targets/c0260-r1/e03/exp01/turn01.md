```python
from collections import Counter, defaultdict
from itertools import combinations, product
import networkx as nx
import numpy as np
from pysat.solvers import Glucose3

# Original vertex v = 2*column + bit. Ports: previous 0, previous 1,
# next 0, next 1. Each row assigns the four ports to the two split halves.
P = ((0, 0, 1, 1), (0, 1, 0, 1), (0, 1, 1, 0))
ports = [tuple(2*((v//2+d) % 5)+b for d in (-1, 1) for b in range(2))
         for v in range(10)]

def action(p):
    moves = [None]*10
    for v, w in enumerate(p):
        dest = [ports[w].index(p[u]) for u in ports[v]]
        table = []
        for row in P:
            q = [0]*4
            for i, j in enumerate(dest):
                q[j] = row[i]
            table.append(P.index(tuple(x ^ q[0] for x in q)))
        moves[w] = (v, table)
    return moves

gens = [action([(v+2) % 10 for v in range(10)]),
        action([2*((-(v//2)) % 5)+v%2 for v in range(10)]),
        action([v ^ 1 if v < 2 else v for v in range(10)])]

def orbits():
    seen = set()
    for s in product(range(3), repeat=10):
        if s in seen:
            continue
        seen.add(s)
        stack, weight = [s], 0
        while stack:
            t = stack.pop()
            weight += 1
            for move in gens:
                u = tuple(table[t[v]] for v, table in move)
                if u not in seen:
                    seen.add(u)
                    stack.append(u)
        yield s, weight
    assert len(seen) == 3**10

def build(s):
    edges = []
    for i, a, b in product(range(5), range(2), range(2)):
        v, w = 2*i+a, 2*((i+1) % 5)+b
        edges.append((2*v+P[s[v]][2+b], 2*w+P[s[w]][a]))
    edges.extend((2*v, 2*v+1) for v in range(10))
    g = nx.Graph(edges)
    assert len(g) == 20 and g.number_of_edges() == 30
    assert nx.is_connected(g) and all(d == 3 for _, d in g.degree())
    stars = [[] for _ in range(20)]
    for e, (u, v) in enumerate(edges):
        stars[u].append(e)
        stars[v].append(e)
    L = nx.Graph()
    L.add_nodes_from(range(30))
    for star in stars:
        L.add_edges_from(combinations(star, 2))
    near = [set(nx.single_source_shortest_path_length(L, e, cutoff=2)) - {e}
            for e in L]
    old = L.subgraph(range(20))
    assert all(d == 2 for _, d in old.degree())
    odd = sorted(sorted(c) for c in nx.connected_components(old) if len(c) % 2)
    return edges, g, L, near, odd

# Independent verifier: a matching has two distinct endpoints per edge;
# an induced matching additionally spans no other edge of the full graph.
def verify(edges, g, colors):
    assert len(colors) == 30 and all(c in range(6) for c in colors)
    for c in range(6):
        group = [e for e, k in zip(edges, colors) if k == c]
        ends = {v for e in group for v in e}
        assert len(ends) == 2*len(group)
        assert c < 2 or g.subgraph(ends).number_of_edges() == len(group)

def constructive(L, near, odd):
    if len(odd) in (0, 2):
        cut = []
        if odd:
            a = odd[0][0]
            cut = [a, next(b for b in odd[1] if b not in near[a])]
        alternating = nx.algorithms.bipartite.color(
            L.subgraph(set(range(20)) - set(cut)))
        return ([5 if e in cut else alternating[e] for e in range(20)] +
                [(2, 3, 2, 3, 4)[v//2] for v in range(10)])
    assert len(odd) == 4 and all(len(c) == 5 for c in odd)
    ring = (0, 1, 0, 1, 2)
    colors = [ring[e//4] for e in range(20)]
    colors += [3-ring[v//2-1]-ring[v//2] for v in range(10)]
    assert all(colors[e] != colors[f] for e, f in L.edges())
    matching = [e for e in L if colors[e] == 2]
    for e in matching:
        colors[e] = -1
    def shade(i):
        if i == len(matching):
            return True
        e = matching[i]
        used = {colors[f] for f in near[e]}
        for c in range(2, 6):
            if c not in used:
                colors[e] = c
                if shade(i+1):
                    return True
        colors[e] = -1
        return False
    assert shade(0)
    return colors

def unrestricted_sat(L, near):
    def x(e, c):
        return 6*e+c+1
    clauses = []
    for e in range(30):
        clauses.append([x(e, c) for c in range(6)])
        clauses.extend([-x(e, a), -x(e, b)] for a, b in combinations(range(6), 2))
        for f in sorted(near[e]):
            if e < f:
                clauses.extend([-x(e, c), -x(f, c)]
                               for c in range(0 if L.has_edge(e, f) else 2, 6))
    with Glucose3(bootstrap_with=clauses) as solver:
        if not solver.solve():
            return None
        model = set(solver.get_model())
    rows = [[c for c in range(6) if x(e, c) in model] for e in range(30)]
    assert all(len(row) == 1 for row in rows)
    return [row[0] for row in rows]

by_orbit, by_label, scores = Counter(), Counter(), Counter()
ranked = []
for s, weight in orbits():
    edges, g, L, near, odd = build(s)
    verify(edges, g, constructive(L, near, odd))
    by_orbit[len(odd)] += 1
    by_label[len(odd)] += weight
    if odd:
        score = sum(i < j < 20 for i in range(20) for j in near[i])
        ranked.append((-score, s))
        scores[score] += 1
assert sum(by_label.values()) == 59049
ranked.sort()
print("Constructively verified, by old odd-cycle count:")
print("symmetry orbits", sorted(by_orbit.items()), "labeled splits", sorted(by_label.items()))
print("Non-skipped orbits by old-pair score:", sorted(scores.items(), reverse=True))

# Cover the first 64 split orbits and the first 64 abstractly nonisomorphic
# graphs, in case forgetting the split matching merges some leading orbits.
buckets = defaultdict(list)
distinct = solved = distinct_at_64 = 0
first64_scores, distinct64_scores = Counter(), Counter()
for rank, (negscore, s) in enumerate(ranked, 1):
    if rank > 64 and distinct >= 64:
        break
    edges, g, L, near, odd = build(s)
    A = nx.to_numpy_array(g, nodelist=range(20), dtype=np.int64)
    B = A @ A
    diagonals = []
    for _ in range(8):
        B = B @ A
        diagonals.append(B.diagonal().tolist())
    sig = list(zip(*diagonals))
    nx.set_node_attributes(g, dict(enumerate(sig)), "walks")
    bucket = buckets[tuple(sorted(sig))]
    fresh = not any(nx.is_isomorphic(g, h, node_match=lambda a, b: a["walks"] == b["walks"])
                    for h in bucket)
    if fresh:
        bucket.append(g)
        distinct += 1
        distinct64_scores[-negscore] += 1
    if rank <= 64:
        first64_scores[-negscore] += 1
        distinct_at_64 = distinct
    if rank > 64 and not fresh:
        continue
    colors = unrestricted_sat(L, near)
    if colors is None:
        print("Unexpected UNSAT, split =", s, flush=True)
        raise AssertionError("UNSAT contradicts independently verified constructive witness")
    verify(edges, g, colors)
    solved += 1
    if rank == 1:
        dist = dict(nx.all_pairs_shortest_path_length(L))
        minima = [min((dist[e][f] for e, f in combinations(range(30), 2)
                       if colors[e] == colors[f] == c), default=None) for c in range(6)]
        print("Top witness: split", ''.join(map(str, s)), "score", -negscore,
              "old odd lengths", list(map(len, odd)), "SAT colors", ''.join(map(str, colors)),
              "min distance by color", minima)
print("Top split orbits:", sum(first64_scores.values()), "distinct abstract graphs:", distinct_at_64,
      "score histogram:", sorted(first64_scores.items(), reverse=True))
print("Top distinct abstract graphs:", distinct, "score histogram:", sorted(distinct64_scores.items(), reverse=True))
print("Unrestricted SAT models independently verified:", solved)
```
