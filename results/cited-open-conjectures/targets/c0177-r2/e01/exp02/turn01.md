```python
from itertools import combinations, permutations, product, combinations_with_replacement
from collections import Counter
import networkx as nx
from pysat.solvers import Glucose3

# Enumerate in discovery order: when processing i, each still-missing
# neighbour is either already discovered or receives the next unused label.
def discovery_graphs(n):
    rows = [0] * n
    def visit(i, m):
        if i == m:
            if m == n:
                yield tuple(rows)
            return
        need = 3 - rows[i].bit_count()
        old = [j for j in range(i + 1, m) if rows[j].bit_count() < 3]
        for k in range(max(0, need - (n - m)), min(need, len(old)) + 1):
            new_m = m + need - k
            for chosen in combinations(old, k):
                targets = chosen + tuple(range(m, new_m))
                for j in targets:
                    rows[i] ^= 1 << j
                    rows[j] ^= 1 << i
                yield from visit(i + 1, new_m)
                for j in targets:
                    rows[i] ^= 1 << j
                    rows[j] ^= 1 << i
    yield from visit(0, 1)

# Mark precisely the discovery-order labellings of a completed graph.
def discovery_images(rows):
    n = len(rows)
    adj = [tuple(j for j in range(n) if row >> j & 1) for row in rows]
    def visit(i, order, seen):
        if len(order) == n:
            pos = {v: j for j, v in enumerate(order)}
            yield tuple(sum(1 << pos[w] for w in adj[v]) for v in order)
            return
        fresh = tuple(w for w in adj[order[i]] if not (seen >> w & 1))
        next_seen = seen | rows[order[i]]
        for tail in permutations(fresh):
            yield from visit(i + 1, order + tail, next_seen)
    for v in range(n):
        yield from visit(0, (v,), 1 << v)

def bases(n):
    seen = set()
    for rows in discovery_graphs(n):
        if rows in seen:
            continue
        seen.update(discovery_images(rows))
        assert rows in seen
        g = nx.Graph()
        g.add_nodes_from(range(n))
        g.add_edges_from((i, j) for i in range(n) for j in range(i + 1, n)
                         if rows[i] >> j & 1)
        assert nx.is_connected(g) and all(d == 3 for _, d in g.degree())
        yield g

S = (1, 1, 2, 3)
V = list(product(*(range(s + 1) for s in S)))
def var(v, c):
    return 4*v + c + 1

def instance(g):
    D = dict(nx.all_pairs_shortest_path_length(g))
    F = []
    for v in g:
        F.append([var(v, c) for c in range(4)])
        F.extend([-var(v, a), -var(v, b)] for a, b in combinations(range(4), 2))
    for u, v in combinations(g, 2):
        F.extend([-var(u, c), -var(v, c)] for c, s in enumerate(S) if D[u][v] <= s)
    return F, D

def subdivide(g, edge):
    h = g.copy()
    u, v = edge
    r = len(g)
    h.remove_edge(u, v)
    h.add_edges_from([(u, r), (v, r)])
    return h, r

def table(h, r):
    F, D = instance(h)
    mask = 0
    with Glucose3(bootstrap_with=F) as sat:
        for i, d in enumerate(V):
            units = [-var(v, c) for v in h for c in range(4) if D[r][v] < d[c]]
            if sat.solve(assumptions=units):
                mask |= 1 << i
                # Independently validate the returned partition against graph distances.
                model = sat.get_model()
                groups = [[v for v in h if model[var(v, c)-1] == var(v, c)]
                          for c in range(4)]
                assert sorted(v for group in groups for v in group) == sorted(h)
                for c, group in enumerate(groups):
                    assert all(D[r][v] >= d[c] for v in group)
                    assert all(D[u][v] > S[c] for u, v in combinations(group, 2))
    return mask

compatible = [sum(1 << j for j, e in enumerate(V)
                  if all(a + 1 + b > s for a, b, s in zip(d, e, S)))
              for d in V]
def partners(mask):
    ans = 0
    for i, allowed in enumerate(compatible):
        if mask >> i & 1:
            ans |= allowed
    return ans

def maximal(mask):
    feasible = [d for i, d in enumerate(V) if mask >> i & 1]
    return [d for d in feasible if not any(d != e and all(a <= b for a, b in zip(d, e))
                                           for e in feasible)]

def join(h, r, k, q):
    j = nx.disjoint_union(h, k)
    j.add_edge(r, len(h) + q)
    return j

P = nx.petersen_graph()
with Glucose3(bootstrap_with=instance(P)[0]) as sat:
    assert not sat.solve()
ph, pr = subdivide(P, (0, 1))
pm = table(ph, pr)
assert pm >> V.index((1, 0, 2, 3)) & 1 and partners(pm) & pm
with Glucose3(bootstrap_with=instance(join(ph, pr, ph, pr))[0]) as sat:
    assert sat.solve()
print("Petersen controls: bare UNSAT, joined SAT; lobe maxima", maximal(pm), flush=True)

counts = Counter()
reps = {}
probe = V.index((0, 0, 0, 2))
print("n bases edge_choices SAT_queries affirmative distinct_tables forced_near_3", flush=True)
for n, expected in [(4, 1), (6, 2), (8, 5), (10, 19), (12, 85)]:
    loc = Counter()
    ng = 0
    for g in bases(n):
        ng += 1
        for edge in g.edges():
            h, r = subdivide(g, edge)
            m = table(h, r)
            loc[m] += 1
            if m not in reps:
                reps[m] = (h, r)
    assert ng == expected
    counts.update(loc)
    total = sum(loc.values())
    print(n, ng, total, len(V)*total, sum(t.bit_count()*f for t, f in loc.items()),
          len(loc), sum(f for t, f in loc.items() if not (t >> probe & 1)), flush=True)

common = (1 << len(V)) - 1
for t in counts:
    common &= t
print("total edge choices", sum(counts.values()), "types", len(counts),
      "uncolourable lobes", counts[0], "maximal universal vectors", maximal(common))
bad = []
for t, u in combinations_with_replacement(counts, 2):
    if t and u and not (partners(t) & u):
        bad.append((t, u))
print("incompatible colourable table-type pairs, including self pairs:", len(bad))
for t, f in sorted(counts.items()):
    print("table", hex(t), "multiplicity", f)
if bad:
    t, u = min(bad, key=lambda p: sum(len(reps[m][0]) for m in p))
    h, r = reps[t]
    k, q = reps[u]
    j = join(h, r, k, q)
    with Glucose3(bootstrap_with=instance(j)[0]) as sat:
        assert not sat.solve()
    print("full CNF UNSAT; roots", r, len(h)+q, "edges", sorted(j.edges()))
```
