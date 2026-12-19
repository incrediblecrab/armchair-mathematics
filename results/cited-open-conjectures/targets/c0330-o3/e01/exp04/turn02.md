```python
from collections import Counter
from itertools import combinations
import networkx as nx
from pysat.card import ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Solver

# k=6, s=4, h=8. Allow every forest shape and every omission mask of
# size 0..3. Require all six core vertices to occur in an omission mask.
h, q = 8, 6
colors = range(q)
types = [nx.empty_graph(1)]
for size in range(2, h + 1):
    types.extend(nx.nonisomorphic_trees(size))

def forests(left, start=0, parts=()):
    if not left:
        yield nx.disjoint_union_all(parts)
        return
    for i in range(start, len(types)):
        t = types[i]
        if len(t) > left:
            break
        yield from forests(left - len(t), i, parts + (t,))

def max_omissions(F):
    order = sorted(F, key=lambda x: -F.degree(x))
    F = nx.relabel_nodes(F, {x: i for i, x in enumerate(order)})
    pool = IDPool()
    m = [[pool.id(("omit", x, b)) for b in colors] for x in range(h)]
    clauses = [[m[x][b] for x in range(h)] for b in colors]
    dist = dict(nx.all_pairs_shortest_path_length(F))
    upper = 0

    # Core labels are interchangeable: sort their omission columns lexically.
    for b in range(q - 1):
        p = pool.id()
        clauses.append([p])
        for x in range(h):
            a, d = m[x][b:b+2]
            t = pool.id()
            clauses.extend(([-p, a, -d], [-p, a, d, t], [-p, -a, -d, t]))
            p = t

    for x in range(h):
        cap = 3 if all(dist[x].get(y, h) <= 2 for y in range(h)) else 2
        upper += cap
        clauses.extend([-m[x][b] for b in A] for A in combinations(colors, cap + 1))
        if cap == 3:
            # For missing xb with |M_x|=3, a common 4-clique needs a
            # forest neighbor z whose mask is contained in M_x minus {b}.
            for A in combinations(colors, 3):
                for b in A:
                    witnesses = []
                    for z in F[x]:
                        w = pool.id(("subset", z, tuple(d for d in A if d != b)))
                        witnesses.append(w)
                        for d in colors:
                            if d == b or d not in A:
                                clauses.append([-w, -m[z][d]])
                    clauses.append([-m[x][d] for d in A] + witnesses)

    for x, y in combinations(range(h), 2):
        if F.has_edge(x, y):
            continue
        u = [pool.id() for _ in colors]
        for b in colors:
            a, d, t = m[x][b], m[y][b], u[b]
            clauses.extend(([-a, t], [-d, t], [a, d, -t]))
        mids = set(F[x]) & set(F[y])
        cap = 3 if mids else 2
        clauses.extend([-u[b] for b in A] for A in combinations(colors, cap + 1))
        if mids:
            z, = mids
            for A in combinations(colors, 3):
                for d in colors:
                    if d not in A:
                        clauses.append([-u[b] for b in A] + [u[d], -m[z][d]])

    # This optimizes a necessary condition, not saturation itself. If even
    # this upper bound misses the budget, no longest-path test is needed.
    bits = sum(m, [])
    with ITotalizer(lits=[-v for v in bits], ubound=len(bits)-h,
                    top_id=pool.top) as card:
        with Solver(name="g4", bootstrap_with=clauses + card.cnf.clauses) as sol:
            lo, hi = h, upper  # singleton masks covering K6 attain h
            assert sol.solve(assumptions=[-card.rhs[len(bits)-lo]])
            while lo < hi:
                mid = (lo + hi + 1) // 2
                if sol.solve(assumptions=[-card.rhs[len(bits)-mid]]):
                    lo = mid
                else:
                    hi = mid - 1
            return lo

hist = Counter()
for F in forests(h):
    c = nx.number_connected_components(F)
    D = max_omissions(F)
    hist[c, D] += 1
    if D >= 17 - c:
        print("budget survivor:", c, D, sorted(F.edges()), flush=True)

print("c | D needed to beat 55 | {maximum feasible D: number of forest shapes}")
for c in range(1, h + 1):
    print(c, 17-c, {d: hist[c, d] for cc, d in sorted(hist) if cc == c})
print("total forest shapes:", sum(hist.values()))
```
