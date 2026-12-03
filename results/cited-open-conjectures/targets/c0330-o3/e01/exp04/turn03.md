```python
from collections import Counter, defaultdict
from itertools import combinations
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# At h=8 no covered-core assignment beat 55. Test the boundary |E|=55
# itself, including exact P6 searches before and after each missing edge.
h, q, s, k = 8, 6, 4, 6
types = [nx.empty_graph(1)]
for size in range(2, h + 1):
    types.extend(nx.nonisomorphic_trees(size))

def forests(left, start=0, parts=()):
    if not left:
        yield nx.disjoint_union_all(parts)
    else:
        for i in range(start, len(types)):
            if len(types[i]) > left:
                break
            yield from forests(left-len(types[i]), i, parts+(types[i],))

def assignments(F, c):
    pool = IDPool()
    m = [[pool.id(("omit", x, b)) for b in range(q)] for x in range(h)]
    clauses = [[m[x][b] for x in range(h)] for b in range(q)]
    for b in range(q-1):
        p = pool.id()
        clauses.append([p])
        for x in range(h):
            a, d = m[x][b:b+2]
            t = pool.id()
            clauses.extend(([-p, a, -d], [-p, a, d, t], [-p, -a, -d, t]))
            p = t
    dist = dict(nx.all_pairs_shortest_path_length(F))
    for x in range(h):
        cap = 3 if all(dist[x].get(y, h) <= 2 for y in F) else 2
        clauses.extend([-m[x][b] for b in A] for A in combinations(range(q), cap+1))
        if cap == 3:
            for A in combinations(range(q), 3):
                for b in A:
                    keep = set(A)-{b}
                    witnesses = []
                    for z in F[x]:
                        w = pool.id(("subset", z, tuple(sorted(keep))))
                        witnesses.append(w)
                        clauses.extend([-w, -m[z][d]] for d in range(q) if d not in keep)
                    clauses.append([-m[x][d] for d in A] + witnesses)
    for x, y in combinations(range(h), 2):
        if F.has_edge(x, y):
            continue
        u = [pool.id() for _ in range(q)]
        for a, b, d in zip(m[x], m[y], u):
            clauses.extend(([-a, d], [-b, d], [a, b, -d]))
        mids = set(F[x]) & set(F[y])
        cap = 3 if mids else 2
        clauses.extend([-u[b] for b in A] for A in combinations(range(q), cap+1))
        if mids:
            z, = mids
            for A in combinations(range(q), 3):
                for b in set(range(q))-set(A):
                    clauses.append([-u[d] for d in A]+[u[b], -m[z][b]])
    bits = sum(m, [])
    clauses += CardEnc.equals(bits, bound=16-c, vpool=pool,
                              encoding=EncType.seqcounter).clauses
    with Solver(name="g4", bootstrap_with=clauses) as sol:
        while sol.solve():
            model = set(sol.get_model())
            yield tuple(sum(1 << b for b in range(q) if m[x][b] in model)
                        for x in range(h))
            sol.add_clause([-v if v in model else v for v in bits])

def contains(adj):
    full = (1 << len(adj))-1
    def path(options, avail, left):
        while options:
            v = options & -options
            options ^= v
            if left == 1:
                return True
            rest = avail ^ v
            if path(adj[v.bit_length()-1] & rest, rest, left-1):
                return True
        return False
    def center(options, common, left):
        if common.bit_count() < left+k or options.bit_count() < left:
            return False
        if not left:
            return path(common, common, k)
        while options:
            v = options & -options
            options ^= v
            N = adj[v.bit_length()-1]
            if center(options & N, common & N, left-1):
                return True
        return False
    return center(full, full, s)

stats = defaultdict(Counter)
best = None
for F in forests(h):
    c = nx.number_connected_components(F)
    order = sorted(F, key=lambda x: (-F.degree(x), x))
    F = nx.relabel_nodes(F, dict(zip(order, range(h))))
    for masks in assignments(F, c):
        stats[c]["assignments"] += 1
        adj = [0]*(h+q)
        def flip(x, y):
            adj[x] ^= 1 << y
            adj[y] ^= 1 << x
        for x, y in combinations(range(q), 2):
            flip(x, y)
        for x, y in F.edges():
            flip(x+q, y+q)
        for x, mask in enumerate(masks):
            for b in range(q):
                if not (mask >> b) & 1:
                    flip(x+q, b)
        assert sum(a.bit_count() for a in adj) == 2*55
        if contains(adj):
            stats[c]["already_contains_H"] += 1
            continue
        stats[c]["H_free"] += 1
        failures = []
        for x, y in combinations(range(q+h), 2):
            if (adj[x] >> y) & 1:
                continue
            flip(x, y)
            if not contains(adj):
                failures.append((x, y))
            flip(x, y)
        stats[c]["saturated"] += int(not failures)
        stats[c]["fewest_failed_additions"] = min(
            stats[c].get("fewest_failed_additions", 37), len(failures))
        if best is None or len(failures) < best[0]:
            best = (len(failures), sorted(F.edges()), masks, failures)
for c in sorted(stats):
    print("components", c, dict(stats[c]))
print("closest H-free boundary graph (failure count, forest edges, omission bitmasks, failed additions):", best)
```
