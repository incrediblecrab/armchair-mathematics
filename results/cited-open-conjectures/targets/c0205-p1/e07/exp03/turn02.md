```python
from collections import Counter, defaultdict
from itertools import combinations
import networkx as nx
from pysat.card import CardEnc, ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Solver

# Measure the obstruction independently: minimize the number of heavy arcs,
# first under the degree conditions alone, then under all 79 deletion checks.
# Neither optimization assumes minimality, a forest, or a bound on q.
V = range(12)
bits = [1 << v for v in V]
ALL = (1 << 12) - 1
def mask(vertices):
    return sum(bits[v] for v in vertices)

E = [(u, v) for u in V for v in V if u != v and
     (max(u, v) >= 9 or (u // 3 <= v // 3 and u % 3 <= v % 3))]
idx = {e: i for i, e in enumerate(E, 1)}
deletions = [mask(s) for k in range(3) for s in combinations(V, k)]
assert len(E) == 87 and len(deletions) == 79

def rows_cols(edges):
    rows, cols = [0]*12, [0]*12
    for u, v in edges:
        rows[u] |= bits[v]
        cols[v] |= bits[u]
    return rows, cols

def reach(rows, root, alive):
    seen = todo = root
    while todo:
        b = todo & -todo
        todo ^= b
        new = rows[b.bit_length()-1] & alive & ~seen
        todo |= new
        seen |= new
    return seen

def cuts(edges):
    rows, cols = rows_cols(edges)
    bad = set()
    for s in deletions:
        alive = ALL ^ s
        root = alive & -alive
        x, y = reach(rows, root, alive), reach(cols, root, alive)
        if x != alive:
            bad.add((x, alive ^ x))
        if y != alive:
            bad.add((alive ^ y, y))
    return bad

def check_degrees(edges, A):
    rows, cols = rows_cols(edges)
    for v in V:
        o, i = rows[v].bit_count(), cols[v].bit_count()
        assert (o == 3 and i >= 4) if bits[v] & A else (o >= 4 and i == 3)

def degree_opt(A, H):
    # Bounded integral circulation: source -> tails -> heads -> sink -> source.
    G = nx.DiGraph()
    G.add_nodes_from(range(26), demand=0)
    def arc(u, v, lo, hi, cost=0):
        assert lo <= hi
        G.add_edge(u, v, capacity=hi-lo, weight=cost)
        G.nodes[u]["demand"] += lo
        G.nodes[v]["demand"] -= lo
    for v in V:
        a = bool(A & bits[v])
        arc(24, v, 3 if a else 4, 3 if a else 11)
        arc(12+v, 25, 4 if a else 3, 11 if a else 3)
    for u, v in E:
        arc(u, 12+v, 0, 1, int((u, v) in H))
    arc(25, 24, 0, 87)
    try:
        optimum, flow = nx.network_simplex(G)
    except nx.NetworkXUnfeasible:
        return None, None
    edges = {(u, v) for u, v in E if flow[u][12+v]}
    check_degrees(edges, A)
    assert len(edges & H) == optimum
    return optimum, edges

def strong_opt(A, H, lower, initial):
    if not cuts(initial):
        return lower, initial
    p = IDPool(start_from=88)
    with Solver(name="g4") as sol:
        for v in V:
            a = bool(A & bits[v])
            for side, low in ((0, a), (1, not a)):
                ids = [idx[e] for e in E if e[side] == v]
                op = CardEnc.equals if low else CardEnc.atleast
                sol.append_formula(op(ids, bound=3 if low else 4, vpool=p).clauses)
        hs = [idx[e] for e in sorted(H)]
        with ITotalizer(lits=hs, ubound=len(hs), top_id=p.top) as total:
            sol.append_formula(total.cnf.clauses)
            for cap in range(lower, len(hs)+1):
                ass = [-total.rhs[cap]] if cap < len(hs) else []
                while sol.solve(assumptions=ass):
                    model = set(sol.get_model())
                    edges = {e for e in E if idx[e] in model}
                    bad = cuts(edges)
                    if not bad:
                        check_degrees(edges, A)
                        assert len(edges & H) == cap
                        return cap, edges
                    for x, y in sorted(bad):
                        sol.add_clause([idx[u, v] for u, v in E
                                        if bits[u] & x and bits[v] & y])
    return None, None

profiles = defaultdict(Counter)
best = None
best_graph = None
for rest in combinations([v for v in V if v not in (0, 8)], 5):
    A = bits[8] | mask(rest)
    H = {(u, v) for u, v in E if not (bits[u] & A) and bits[v] & A}
    h0, initial = degree_opt(A, H)
    h1, edges = (None, None) if initial is None else strong_opt(A, H, h0, initial)
    profiles[(A >> 9).bit_count()][h0, h1] += 1
    if h1 is not None and (best is None or h1 < best):
        best, best_graph = h1, (A, H, edges)

print("All labelled assignments; (degree-only minimum h, strong minimum h): count")
for f, counts in sorted(profiles.items()):
    print("|A intersect F| =", f, sorted(counts.items(), key=str))
assert sum(sum(c.values()) for c in profiles.values()) == 252
if best_graph is not None:
    A, H, edges = best_graph
    rows, cols = rows_cols(edges)
    removable = sorted(e for e in edges if not cuts(edges - {e}))
    assert set(removable) <= H
    print("Sharp strong minimum h =", best, "A mask =", A, "row masks =", rows)
    print("degrees (in,out) =", [(cols[v].bit_count(), rows[v].bit_count()) for v in V])
    print("strong deletions passed =", len(deletions), "arc count =", len(edges),
          "critical heavy =", sorted((edges & H) - set(removable)),
          "removable heavy =", removable)
```
