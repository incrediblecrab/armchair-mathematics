```python
from itertools import combinations
from collections import defaultdict
from pysat.formula import IDPool
from pysat.card import ITotalizer
from pysat.solvers import Solver

V = set(range(12))
X = {0, 1, 2, 6, 7, 8}
Y = V - X
B = {(u, (u+d) % 12) for u in V for d in (-1, 1)}
H = {(u, v) for u in Y for v in X}
C = sorted((u, v) for u in V for v in V if u != v and
           (u, v) not in B and not (u in X and v in Y))
pool = IDPool()
var = {e: pool.id(("arc", e)) for e in C}
cnf = []

def exactly(lits, k):
    cnf.extend([-a for a in t] for t in combinations(lits, k+1))
    cnf.extend(list(t) for t in combinations(lits, len(lits)-k+1))

for u in sorted(V):
    exactly([var[e] for e in C if e[0] == u], 1 if u in X else 2)
    exactly([var[e] for e in C if e[1] == u], 2 if u in X else 1)

def shores(S, omit=None):
    unseen = V - S
    comps = []
    while unseen:
        u = min(unseen)
        unseen.remove(u)
        comp, stack = {u}, [u]
        while stack:
            a = stack.pop()
            for b in ((a-1) % 12, (a+1) % 12):
                if b in unseen and (a, b) != omit and (b, a) != omit:
                    unseen.remove(b)
                    comp.add(b)
                    stack.append(b)
        comps.append(comp)
    for k in range(1, len(comps)):
        for t in combinations(comps, k):
            P = set.union(*t)
            yield P, V - S - P

def crossing(P, Q):
    return frozenset(var[u, v] for u, v in C if u in P and v in Q)

raw = defaultdict(set)
norders = 0
for pair in combinations(sorted(V), 2):
    S = set(pair)
    for P, Q in shores(S):
        norders += 1
        F = crossing(P, Q)
        cnf.append(sorted(F))
        for e in H - B:
            if var[e] in F:
                raw[e].add(F - {var[e]})
    for e in H & B:
        u, v = e
        if u in S or v in S:
            continue
        for P, Q in shores(S, e):
            if u in P and v in Q:
                raw[e].add(crossing(P, Q))
assert norders == 108

solver = Solver(name="g4", bootstrap_with=cnf)
assert solver.solve()
flags = []
feasible_counts = {}
for e in sorted(H):
    required = [] if e in B else [var[e]]
    feasible = []
    for F in sorted(raw[e], key=lambda s: (len(s), sorted(s))):
        if any(G <= F for G in feasible):
            continue
        if solver.solve(assumptions=required + [-a for a in sorted(F)]):
            feasible.append(F)
    feasible_counts[e] = len(feasible)
    if not feasible:
        continue
    p = pool.id(("private", e))
    flags.append(p)
    if required:
        solver.add_clause([-p, var[e]])
    witnesses = []
    for F in feasible:
        w = pool.id(("witness", e, F))
        witnesses.append(w)
        for a in F:
            solver.add_clause([-w, -a])
    solver.add_clause([-p] + witnesses)

print("Feasible undominated cut patterns by heavy arc:", feasible_counts, flush=True)

# Lex-leaders only for automorphisms of the template, including reversal
# precisely when the vertex permutation exchanges X and Y.
for sign in (1, -1):
    for shift in range(12):
        f = [(shift + sign*u) % 12 for u in range(12)]
        imageX = {f[u] for u in X}
        if imageX not in (X, Y):
            continue
        pref = None
        for u, v in C:
            a = var[u, v]
            b = var[(f[u], f[v]) if imageX == X else (f[v], f[u])]
            if a == b:
                continue
            g = [] if pref is None else [-pref]
            solver.add_clause(g + [-a, b])
            z = pool.id()
            solver.add_clause(g + [-a, z])
            solver.add_clause(g + [b, z])
            pref = z

deletions = [set(t) for k in range(3) for t in combinations(sorted(V), k)]
assert len(deletions) == 79

def verify(model):
    positive = set(model)
    A = B | {e for e in C if var[e] in positive}
    rows = [{v for a, v in A if a == u} for u in range(12)]
    cols = [{a for a, v in A if v == u} for u in range(12)]
    assert len(A) == 42 and len(A & H) == 10
    assert all((len(rows[u]), len(cols[u])) ==
               ((3, 4) if u in X else (4, 3)) for u in V)

    def reach(start, S, omit=None):
        seen, stack = {start}, [start]
        while stack:
            u = stack.pop()
            for v in rows[u] - S - seen:
                if (u, v) != omit:
                    seen.add(v)
                    stack.append(v)
        return seen

    for S in deletions:
        assert all(reach(u, S) == V-S for u in V-S)
    cuts = {}
    for u, v in sorted(A):
        for S in deletions:
            if u in S or v in S:
                continue
            P = reach(u, S, (u, v))
            if v not in P:
                Q = V - S - P
                assert {(a,b) for a,b in A if a in P and b in Q} == {(u,v)}
                cuts[u,v] = (sorted(P), sorted(S))
                break
    assert A-H <= cuts.keys()
    private = sorted(H & cuts.keys())
    print("79/79 strong; critical", len(cuts), "/42; heavy cycle/chord",
          len(set(private) & B), len(set(private) - B),
          "\nrow masks", tuple(sum(1 << v for v in r) for r in rows),
          "\nprivate heavy (arc, (P,S))", [(e, cuts[e]) for e in private],
          "\ndispensable heavy", sorted((A & H) - set(private)), flush=True)
    return len(private)

assert solver.solve()
best = verify(solver.get_model())
hi = min(10, len(flags))
if best < hi:
    with ITotalizer(lits=[-p for p in flags], ubound=len(flags)-1,
                    top_id=pool.top) as tot:
        solver.append_formula(tot.cnf.clauses)
        while best < hi:
            t = (best + hi + 1) // 2
            sat = solver.solve(assumptions=[-tot.rhs[len(flags)-t]])
            print("at least", t, "private heavy arcs:", "SAT" if sat else "UNSAT",
                  flush=True)
            if sat:
                best = verify(solver.get_model())
                assert t <= best <= hi
            else:
                hi = t-1
print("EXACT OPTIMUM", best, "of 10 heavy;", 32+best, "of 42 critical")
solver.delete()
```
