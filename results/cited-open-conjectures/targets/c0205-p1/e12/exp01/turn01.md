```python
from itertools import combinations, count
from pysat.solvers import Solver

V = range(12)
a, b, bp, z = 0, 1, 2, 3
A, B = {a, 4, 5, 6, 7}, {b, bp, 8, 9, 10, 11}
g = (0, 1, 2, 3, 5, 4, 7, 6, 9, 8, 11, 10)
E = [(u, v) for u in V for v in V if u != v]
rep = {e: min(e, (g[e[0]], g[e[1]])) for e in E}
orbit = {e: i for i, e in enumerate(sorted(set(rep.values())), 1)}
L = {e: orbit[rep[e]] for e in E}
assert len(orbit) == 72
T, H = sorted(B | {z}), sorted(A | {z})
heavy = [(u, v) for u in T for v in H if u != v]
hreps = sorted({rep[e] for e in heavy})
matching = {(4, 8), (5, 9)}

ALL = (1 << 12) - 1
bits = [tuple(v for v in V if m >> v & 1) for m in range(ALL + 1)]
deletions = [m for m in range(ALL + 1) if m.bit_count() <= 2]
assert len(deletions) == 79

# A nonempty proper shore must have an outgoing arc after deletion.
# Testing exactly two deletions suffices: a failed smaller deletion can
# be extended while retaining one vertex on each side of its failed cut.
strong_cnf = set()
for s in deletions:
    if s.bit_count() != 2:
        continue
    live = ALL ^ s
    x = (live - 1) & live
    while x:
        y = live ^ x
        strong_cnf.add(tuple(sorted({L[u, v] for u in bits[x] for v in bits[y]})))
        x = (x - 1) & live

# The degrees and matching force 12 heavy edges on 13 copies; requiring
# every undirected cut to be crossed makes the heavy graph a tree.
ends = [(T.index(u), len(T) + H.index(v), L[u, v]) for u, v in heavy]
tree_cnf = set()
for x in range(1, 1 << (len(T) + len(H) - 1)):
    tree_cnf.add(tuple(sorted({lit for i, j, lit in ends if ((x >> i) ^ (x >> j)) & 1})))

def exact(solver, literals, d):
    # Choose positions, not distinct literals: fixed vertices can see both
    # members of one orbit, and both must count toward their degree.
    for size, sign in ((d + 1, -1), (len(literals) - d + 1, 1)):
        for group in combinations(literals, size):
            solver.add_clause([sign * lit for lit in set(group)])

def masks(model):
    positive = {l for l in model if l > 0}
    return tuple(sum(1 << v for v in V if u != v and L[u, v] in positive) for u in V)

def reach(rows, root, live):
    seen = 1 << root
    todo = seen
    while todo:
        t = todo & -todo
        todo ^= t
        new = rows[t.bit_length() - 1] & live & ~seen
        todo |= new
        seen |= new
    return seen

def deletion_checks(rows):
    rev = tuple(sum(1 << u for u in V if rows[u] >> v & 1) for v in V)
    checks = []
    for s in deletions:
        live = ALL ^ s
        root = bits[live][0]
        f, r = reach(rows, root, live), reach(rev, root, live)
        assert f == r == live, (s, root, f, r)
        checks.append((s, root, f, r))
    return checks

def hit_certificate(rows):
    print("Outgoing masks, bit j = head j:", rows)
    print("Degrees (in,out):", [(sum(row >> v & 1 for row in rows), rows[v].bit_count()) for v in V])
    print("79 checks (deleted mask, root, forward mask, reverse mask):", deletion_checks(rows))
    for u, v in E:
        if not (rows[u] >> v & 1):
            continue
        minus = list(rows)
        minus[u] ^= 1 << v
        for s in deletions:
            if s & ((1 << u) | (1 << v)):
                continue
            x = reach(minus, u, ALL ^ s)
            if not (x >> v & 1):
                y = ALL ^ (s | x)
                assert [(i, j) for i in bits[x] for j in bits[y] if rows[i] >> j & 1] == [(u, v)]
                print("arc, (X,S,Y) masks:", (u, v), (x, s, y))
                break
        else:
            raise AssertionError(("removable", u, v))

def shard(attach, five):
    label = f"b'->{('a' if attach == a else 'z')}, indegree 5 at {('a' if five == a else 'z')}"
    with Solver(name="g4") as sol:
        for u in A:
            for v in B:
                sol.add_clause([L[u, v] if (u, v) in matching else -L[u, v]])
        for e in ((z, a), (b, a), (b, z), (bp, attach)):
            sol.add_clause([L[e]])
        sol.add_clause([-L[bp, z if attach == a else a]])
        for u in V:
            if u > g[u]:
                continue
            exact(sol, [L[u, v] for v in V if u != v], 3 if u in A else 4)
            exact(sol, [L[v, u] for v in V if u != v], 3 if u in B else 5 if u == five else 4)
        if not sol.solve():
            print(label, "FULL UNSAT already from degrees and fixed arcs", flush=True)
            return
        sol.append_formula(sorted(tree_cnf))
        sol.append_formula(sorted(strong_cnf))
        if not sol.solve():
            print(label, "FULL UNSAT already from tree and connectivity", flush=True)
            return
        control = masks(sol.get_model())
        assert sum((control[u] >> v) & 1 for u, v in heavy) == 12
        print(label, "strong/tree control:", len(deletion_checks(control)), "/79", flush=True)

        fresh = count(73)
        gates = {}
        for e in hreps:
            gate = gates[e] = next(fresh)
            X, S, Y = [[next(fresh) for _ in V] for _ in range(3)]
            for i in V:
                sol.add_clause([X[i], S[i], Y[i]])
                for p, q in combinations((X[i], S[i], Y[i]), 2):
                    sol.add_clause([-p, -q])
            for triple in combinations(S, 3):
                sol.add_clause([-i for i in triple])
            u, v = e
            sol.add_clause([-gate, -L[e], X[u]])
            sol.add_clause([-gate, -L[e], Y[v]])
            # Only the actual arc e is exempt, not its orbit mate. Shore
            # variables are per vertex and have no symmetry constraints.
            for i, j in E:
                if (i, j) != e:
                    sol.add_clause([-X[i], -Y[j], -L[i, j]])

        def test(active):
            return sol.solve(assumptions=[l if e in active else -l for e, l in gates.items()])

        ea, ez = (b, a), (b, z)
        individual = (test({ea}), test({ez}))
        joint = test({ea, ez})
        full = test(set(hreps))
        print(label, "individual (b->a,b->z):", individual, "joint:", joint,
              "ALL 12 JOINTLY:", "SAT" if full else "UNSAT", flush=True)
        if full:
            hit_certificate(masks(sol.get_model()))

print("Arc orbits:", len(orbit), "heavy arc orbits:", len(hreps),
      "distinct connectivity/tree clauses:", len(strong_cnf), len(tree_cnf), flush=True)
for attach in (a, z):
    for five in (a, z):
        shard(attach, five)
```
