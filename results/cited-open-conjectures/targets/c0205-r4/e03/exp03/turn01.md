```python
from itertools import combinations, product
from pysat.solvers import Solver
import networkx as nx

seed = (164, 305, 168, 338, 329, 196, 148, 38, 11)
V = tuple(range(12))
extra = {0: 9, 6: 10, 8: 11}
F = [(u, extra[u]) if u in extra else (u,) for u in range(9)]
old = {(u, v) for u, m in enumerate(seed) for v in range(9) if m >> v & 1}
bundles = [tuple(product(F[u], F[v])) for u, v in sorted(old)]
internal = {(u, w) for u, v in extra.items() for u, w in ((u, v), (v, u))}
E = sorted(set().union(internal, *bundles))
fixed = {b[0] for b in bundles if len(b) == 1}
assert (len(old), len(fixed), len(E) - len(fixed)) == (30, 13, 42)
x = {e: i for i, e in enumerate(E, 1)}
top = len(E)

# Swapping the two labels in each split fiber lets its old label be out-low.
outlow = {u for u in range(9) if seed[u].bit_count() == 3}
inlow = set(V) - outlow
assert outlow == {0, 2, 5, 6, 7, 8}
assert {u for u in range(9) if u not in extra and sum(v == u for _, v in old) == 3} == {1, 3, 4}
heavy = [e for e in E if e[0] not in outlow and e[1] not in inlow]
target = (1, 5)
assert target in fixed and target in heavy

sat = Solver(name="g4")
def clause(c):
    sat.add_clause(list(c))

def fresh():
    global top
    top += 1
    return top

def degree(lits, low):
    k = 3 if low else 4
    if len(lits) < k:
        clause([])
        return
    for t in combinations(lits, len(lits) - k + 1):
        clause(t)
    if low:
        for t in combinations(lits, k + 1):
            clause(-a for a in t)

for b in bundles:
    clause(x[e] for e in b)
for v in V:
    degree([x[e] for e in E if e[0] == v], v in outlow)
    degree([x[e] for e in E if e[1] == v], v in inlow)

def require_critical(e):
    # L = tail side, S = deleted, remainder = head side. If e is absent,
    # L=S=empty is feasible, so this imposes no condition on absent arcs.
    u, v = e
    L = [fresh() for _ in V]
    S = [fresh() for _ in V]
    clause([-x[e], L[u]])
    clause([-L[v]])
    clause([-S[u]])
    clause([-S[v]])
    for i in V:
        clause([-S[i], -L[i]])
    for t in combinations([S[i] for i in V if i not in e], 3):
        clause(-a for a in t)
    for (a, b), z in x.items():
        if (a, b) != e:
            clause([-z, -L[a], L[b], S[b]])

deletions = [s for k in range(3) for s in combinations(V, k)]
assert len(deletions) == 79
whole = (1 << len(V)) - 1
remaining = [whole ^ sum(1 << v for v in s) for s in deletions]

def reach(rows, allowed):
    seen = todo = allowed & -allowed
    while todo:
        b = todo & -todo
        todo ^= b
        new = rows[b.bit_length() - 1] & allowed & ~seen
        todo |= new
        seen |= new
    return seen

known = set()
def strong_model(label):
    rejected = 0
    start = len(known)
    while sat.solve():
        pos = set(z for z in sat.get_model() if z > 0)
        A = {e for e in E if x[e] in pos}
        fwd, rev = [0]*12, [0]*12
        for a, b in A:
            fwd[a] |= 1 << b
            rev[b] |= 1 << a
        bad = set()
        for alive in remaining:
            for rows, reverse in ((fwd, False), (rev, True)):
                side = reach(rows, alive)
                if side == alive:
                    continue
                left, right = side, alive ^ side
                if reverse:
                    left, right = right, left
                c = tuple(x[a,b] for a,b in E if left >> a & 1 and right >> b & 1)
                bad.add(c)
        if not bad:
            print(label, "SAT; rejected models", rejected, "new connectivity cuts", len(known)-start)
            return A
        assert bad.isdisjoint(known)
        for c in sorted(bad):
            clause(c)
        known.update(bad)
        rejected += 1
    print(label, "UNSAT; rejected models", rejected, "new connectivity cuts", len(known)-start)
    return None

def replay(A, label, all_arcs=False):
    G = nx.DiGraph()
    G.add_nodes_from(V)
    G.add_edges_from(A)
    owner = {v: i for i, f in enumerate(F) for v in f}
    assert {(owner[a], owner[b]) for a,b in A if owner[a] != owner[b]} == old
    deg = [(G.out_degree(v), G.in_degree(v)) for v in V]
    assert all((o == 3 and i >= 4) if v in outlow else (i == 3 and o >= 4)
               for v, (o, i) in enumerate(deg))
    survivors = [set(V) - set(s) for s in deletions]
    assert all(nx.is_strongly_connected(G.subgraph(T)) for T in survivors)
    masks = tuple(sum(1 << w for w in G[v]) for v in V)
    print(label, "outmasks", masks, "degree pairs (out,in)", deg, "connectivity 79/79")
    for a,b in (sorted(A) if all_arcs else [target]):
        G.remove_edge(a,b)
        found = False
        for s,T in zip(deletions, survivors):
            if a not in T or b not in T:
                continue
            L = {a} | nx.descendants(G.subgraph(T), a)
            if b not in L:
                assert {(u,v) for u,v in A if u in L and v in T-L} == {(a,b)}
                print("sole crossing", (a,b), "S", s, "L", tuple(sorted(L)))
                found = True
                break
        if not found:
            print("dispensable", (a,b))
        assert found or (not all_arcs and label == "baseline")
        G.add_edge(a,b)

print("degree/quotient only:", sat.solve(), "possible heavy arcs:", len(heavy))
base = strong_model("baseline")
if base is not None:
    replay(base, "baseline")
    require_critical(target)
    diagnostic = strong_model("critical 1->5")
    if diagnostic is not None:
        replay(diagnostic, "diagnostic")
        for e in heavy:
            if e != target:
                require_critical(e)
        final = strong_model("all present heavy arcs critical")
        if final is not None:
            replay(final, "candidate", all_arcs=True)
sat.delete()
```
