```python
from collections import Counter, defaultdict
from itertools import combinations, product
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

V = tuple(range(1, 18))
X, Y = set(V[1::2]), set(V[2::2])
R, C = set(V) - X, set(V) - Y
assert X == set(range(2, 18, 2)) and Y == set(range(3, 18, 2))
sides = [frozenset(I) for b in range(2, 6) for I in combinations(V, b)
         if sum(i // 2 not in I for i in I) == 1]

# The surviving two spiders have arm lengths 3,3,2. No two leaves
# share a neighbor. Each spider has a head leaf regardless of its
# root color, so at least one head leaf v is an X vertex, not z.
# Its edge has small charge 2 at its parent: its connected small
# side is an incoming triple I containing v. Check all such branches.
def leaf_domains(lowtails, lowheads):
    high_tails = set(V) - lowtails
    stages = Counter()
    viable = set()
    for I in (I for I in sides if len(I) == 3):
        for v in sorted(I & lowtails):
            stages["distinguished triples"] += 1
            w1, w2 = sorted(I - {v})
            for S in combinations(sorted(set(V) - I), 3):
                Q = I.union(S)
                stages["triples with separator"] += 1
                # v has one heavy predecessor p outside Q; four
                # distinct light predecessors must be in Q other than v.
                if not high_tails - Q or len((Q - {v}) & lowtails) < 4:
                    continue
                stages["leaf predecessor test"] += 1
                choices = []
                for w in (w1, w2):
                    rows = []
                    for row in combinations(sorted(Q - {w}), 4 if w in lowheads else 5):
                        heavy = frozenset(row) & high_tails
                        if w in lowheads:
                            if len(set(row) & lowtails) > 1:
                                continue  # X->Y is a matching (reversed in second run)
                        elif not heavy:
                            continue  # the two spiders have no isolated copies
                        rows.append(heavy if w not in lowheads else None)
                    choices.append(rows)
                for a, b in product(*choices):
                    stages["pairs of admissible other rows"] += 1
                    if a is not None and b is not None and len(a) == 1 and a == b:
                        continue  # two head leaves with the same heavy predecessor
                    stages["pairs without sibling leaves"] += 1
                    viable.add((v, I))
    print("leaf filter:", dict(stages), "viable distinguished triples:", len(viable))
    return viable

print("incoming head leaf", flush=True)
viable = leaf_domains(X, Y)
print("reversed check: outgoing tail leaf", flush=True)
leaf_domains(Y, X)

pool = IDPool()
A = {(u, v): pool.id(("arc", u, v)) for u in V for v in V if u != v}
cnf = []
def exact(lits, b, gate=None):
    f = CardEnc.equals(lits=list(lits), bound=b, vpool=pool, encoding=EncType.seqcounter)
    cnf.extend(c if gate is None else [-gate, *c] for c in f.clauses)

for u in V:
    exact([A[u, v] for v in V if v != u], 4 if u in X else 5)
    exact([A[v, u] for v in V if v != u], 4 if u in Y else 5)
exact([A[x, y] for x in sorted(X) for y in sorted(Y)], 3)
for rows in ([[A[x, y] for y in sorted(Y)] for x in sorted(X)] +
             [[A[x, y] for x in sorted(X)] for y in sorted(Y)]):
    cnf.extend([-a, -b] for a, b in combinations(rows, 2))

options = defaultdict(list)
leaf_options = defaultdict(list)
for I in sides:
    for incoming in (False, True):
        tight = pool.id()
        boundary = []
        for j in sorted(set(V) - I):
            pairs = [(j, i) if incoming else (i, j) for i in sorted(I)]
            arcs = [A[e] for e in pairs]
            b = pool.id()
            boundary.append(b)
            cnf.append([-b, *arcs])
            cnf.extend([-a, b] for a in arcs)
            for e in pairs:
                u, v = e
                if u not in R or v not in C:
                    continue
                w = pool.id()
                options[e].append(w)
                cnf.extend(([-w, tight], [-w, A[e]]))
                cnf.extend([-w, -A[other]] for other in pairs if other != e)
                if incoming and len(I) == 3 and v in X:
                    leaf_options[v, I].append(w)
        exact(boundary, 4, tight)
for e in A:
    if e[0] in R and e[1] in C:
        cnf.append([-A[e], *options[e]])

leaf = {v: pool.id() for v in sorted(C)}
for v in sorted(C):
    ins = [A[u, v] for u in sorted(R - {v})]
    cnf.append(ins)
    cnf.extend([-leaf[v], -a, -b] for a, b in combinations(ins, 2))
    for a in ins:
        cnf.append([leaf[v], -a, *(b for b in ins if a != b)])
for u in sorted(R):
    for v, t in combinations(sorted(C - {u}), 2):
        cnf.append([-A[u, v], -A[u, t], -leaf[v], -leaf[t]])
cnf.append([leaf[v] for v in sorted(X)])
for v in sorted(X):
    cnf.append([-leaf[v], *(w for (t, I), ws in leaf_options.items() if t == v for w in ws)])

print("cap-5 CNF before verified leaf exclusions:", pool.top, "variables,", len(cnf), "clauses", flush=True)
with Solver(name="g4", bootstrap_with=cnf) as solver:
    solver.conf_budget(2000)
    ans = solver.solve_limited()
    print("before row exclusions (None is budget only):", ans, flush=True)
    exclusions = 0
    for (v, I), ws in leaf_options.items():
        if (v, I) not in viable:
            for w in ws:
                solver.add_clause([-leaf[v], -w])
                exclusions += 1
    ans = solver.solve()
    print("verified binary exclusions:", exclusions, "cap-5 SAT:", ans, flush=True)
    if ans:
        model = set(solver.get_model())
        print("arcs:", [e for e, a in A.items() if a in model])
```
