```python
from collections import Counter
from itertools import combinations
import networkx as nx
from pysat.solvers import Solver

s = b"UF???[?PK@@C?A?@????Fg?@_?GS??K?C?A_??WG"
G = nx.from_graph6_bytes(s)
H = nx.from_graph6_bytes(b"FFqbG")
n = len(G)
assert n == 22 and nx.is_connected(G) and all(d == 3 for _, d in G.degree())
assert not nx.isomorphism.GraphMatcher(G, H).subgraph_is_monomorphic()
N = [tuple(sorted(G[v])) for v in range(n)]
print("graph6", s.decode(), "neighbourhoods", N)

# Independent unrestricted test: choose a singleton in each neighbourhood,
# merge the other two classes, and forbid the merged class to equal the singleton.
def pair(a, b):
    return (a, b) if a < b else (b, a)

by_depth = Counter()
by_arity = Counter()
def search(cls, neq, todo):
    by_depth[n - len(todo)] += 1
    if not todo:
        assert all(cls[u] != cls[v] for u, v in G.edges())
        assert all(len({cls[i] for i in ns}) == 2 for ns in N)
        return 1
    best = None
    for v in todo:
        t = [cls[i] for i in N[v]]
        opts = []
        for j in range(3):
            c, a, b = t[j], t[(j+1) % 3], t[(j+2) % 3]
            if c != a and c != b and pair(a, b) not in neq:
                opts.append((min(a,b), max(a,b), c))
        if best is None or len(opts) < len(best):
            pivot, best = v, opts
            if not best:
                break
    by_arity[len(best)] += 1
    total = 0
    rest = tuple(v for v in todo if v != pivot)
    for a, b, c in best:
        newcls = tuple(a if x == b else x for x in cls)
        newneq = {pair(a if u == b else u, a if v == b else v) for u, v in neq}
        newneq.add(pair(a, c))
        assert all(u != v for u,v in newneq)
        total += search(newcls, newneq, rest)
    return total

leaves = search(tuple(range(n)), {pair(u,v) for u,v in G.edges()}, tuple(range(n)))
print("unrestricted feasible selections", leaves, "visited by depth",
      [by_depth[d] for d in range(n+1)], "branch arities", sorted(by_arity.items()))
assert leaves == 0

# Cross-check using a different representation: all pair equalities form an
# equivalence relation, original edges are inequalities, and each N(v) has
# exactly one equal pair. No bound on the number of equivalence classes.
eq = {p: i for i,p in enumerate(combinations(range(n), 2), 1)}
clauses = [[-eq[pair(u,v)]] for u,v in G.edges()]
for i,j,k in combinations(range(n), 3):
    a,b,c = eq[i,j],eq[i,k],eq[j,k]
    clauses.extend([[-a,-b,c],[-a,b,-c],[a,-b,-c]])
for ns in N:
    lits = [eq[p] for p in combinations(ns,2)]
    clauses.append(lits)
    clauses.extend([[-u,-v] for u,v in combinations(lits,2)])
with Solver(name="g4", bootstrap_with=clauses, with_proof=True) as sol:
    assert not sol.solve()
    proof = sol.get_proof()

# Independently check every proof addition by reverse unit propagation.
def conflict(db, assumptions):
    assignment = set(assumptions)
    if any(-lit in assignment for lit in assignment):
        return True
    while True:
        old = len(assignment)
        for cl in db:
            if any(lit in assignment for lit in cl):
                continue
            left = [lit for lit in cl if -lit not in assignment]
            if not left:
                return True
            if len(left) == 1:
                assignment.add(left[0])
        if len(assignment) == old:
            return False

db = [tuple(cl) for cl in clauses]
adds = []
for line in proof:
    if line.startswith("d "):
        continue  # retaining a deleted clause is sound
    cl = tuple(map(int, line.split()))
    assert cl[-1] == 0
    cl = cl[:-1]
    assert conflict(db, [-x for x in cl]), cl
    db.append(cl)
    adds.append(cl)
assert adds and adds[-1] == ()
print("unrestricted CNF variables", len(eq), "clauses", len(clauses),
      "independently verified RUP additions", len(adds))
if len(adds) <= 35:
    print("RUP proof (lexicographically numbered pairs from 1)", adds)
```
