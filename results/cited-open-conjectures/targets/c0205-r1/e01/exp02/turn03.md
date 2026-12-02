```python
from itertools import combinations
from functools import lru_cache
from threading import Timer
from time import monotonic
from pysat.formula import IDPool
from pysat.card import ITotalizer
from pysat.solvers import Glucose4

# Local tests are exact even when the other two blocks are thinned.
# In B-S the set reachable internally from x contains at least 3-|S∩B|
# exit ports: its internal outgoing boundary lies in S∩B. Dually the
# vertices that reach y in the next block contain at least 3-|S∩B'|
# entry ports. These two sets must meet on a matching edge for |S|<=2.
# Thus every surviving vertex reaches every vertex of the next block.
def indices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def side(rows, ports):
    union = [0] * (1 << len(rows))
    for U in range(1, len(union)):
        b = U & -U
        union[U] = union[U ^ b] | rows[b.bit_length() - 1]
        if (union[U] & ~U).bit_count() + (U & ports).bit_count() < 3:
            return False
    return True

def transpose(g):
    h = [0] * len(g)
    for u, row in enumerate(g):
        for v in indices(row):
            h[v] |= 1 << u
    return h

def audit(g, T, I):
    def feasible(g):
        return side(g, T) and side(transpose(g), I)
    assert feasible(g)
    assert all(max(a.bit_count() + ((T >> u) & 1),
                   b.bit_count() + ((I >> u) & 1)) >= 4
               for u, (a, b) in enumerate(zip(g, transpose(g))))
    red = []
    for u, row in enumerate(g):
        for v in indices(row):
            g[u] ^= 1 << v
            if feasible(g):
                red.append((u, v))
            g[u] ^= 1 << v
    return red

def make(n, r):
    T = 7
    I = sum(1 << u for u in (*range(r), *range(3, 6-r)))
    pool = IDPool()
    E = {(u, v): pool.id(('e', u, v)) for u in range(n) for v in range(n) if u != v}
    cuts = set()
    for U in range(1, 1 << n):
        inside = list(indices(U))
        outside = [i for i in range(n) if not U >> i & 1]
        for rev, ports in [(False, T), (True, I)]:
            # Even after removing any 2-|U∩ports| internal boundary vertices,
            # at least one crossing internal arc must remain.
            d = 2 - (U & ports).bit_count()
            if d < 0:
                continue
            assert len(outside) > d
            for gone in combinations(outside, d):
                cuts.add(frozenset(E[v, u] if rev else E[u, v]
                                   for u in inside for v in outside if v not in gone))
    # If C⊂C', satisfying C implies C'. If deletion falsifies C', it also
    # falsifies C. Hence removing supersets preserves all criticality tests.
    minimal = []
    for c in sorted(cuts, key=lambda a: (len(a), sorted(a))):
        if not any(k <= c for k in minimal):
            minimal.append(c)
    cnf = []
    witnesses = {e: [] for e in E.values()}
    for c in minimal:
        clause = sorted(c)
        cnf.append(clause)
        w = pool.id()
        for e in clause:
            witnesses[e].append(w)
        for a, b in combinations(clause, 2):
            cnf.append([-w, -a, -b])
    reds = []
    for e in E.values():
        z = pool.id()
        reds.append(z)
        cnf.append([-e, z] + witnesses[e])
    for u in range(n):
        highout = pool.id()
        for rev, ports, guard in [(False, T, -highout), (True, I, highout)]:
            incident = [E[v, u] if rev else E[u, v] for v in range(n) if v != u]
            needed = 4 - ((ports >> u) & 1)
            for c in combinations(incident, len(incident) - needed + 1):
                cnf.append([guard, *c])

    # Pick a lexicographically minimal labeling under port-preserving swaps.
    for i, j in combinations(range(n), 2):
        if ((T >> i ^ T >> j) | (I >> i ^ I >> j)) & 1:
            continue
        def sw(u):
            return j if u == i else i if u == j else u
        pre = []
        for (u, v), a in E.items():
            b = E[sw(u), sw(v)]
            if a == b:
                continue
            cnf.append(pre + [-a, b])
            p = pool.id()
            cnf.append(pre + [-a, -b, p])
            cnf.append(pre + [a, b, p])
            pre = [-p]
    with ITotalizer(lits=reds, ubound=6, top_id=pool.top) as card:
        cnf.extend(card.cnf.clauses)
        rhs = list(card.rhs)
    return E, T, I, reds, rhs, cnf

started = monotonic()
for n in (6, 7):
    for r in range(4):
        E, T, I, reds, rhs, cnf = make(n, r)
        lb, ub = 0, None
        print("size,overlap", n, r, "clauses", len(cnf), flush=True)
        with Glucose4(bootstrap_with=cnf) as solver:
            for bound in (3, 1, 2, 0, 4, 5, 6):
                if bound < lb or (ub is not None and bound >= ub):
                    continue
                assumptions = [-z for z in reds] if bound == 0 else [-rhs[bound]]
                timer = Timer(4.0, solver.interrupt)
                timer.start()
                try:
                    ans = solver.solve_limited(assumptions=assumptions, expect_interrupt=True)
                finally:
                    timer.cancel()
                    timer.join()
                    solver.clear_interrupt()
                if ans is False:
                    lb = max(lb, bound + 1)
                    print("  <=", bound, "UNSAT", flush=True)
                elif ans is True:
                    truth = set(solver.get_model())
                    g = [0] * n
                    for (u, v), e in E.items():
                        if e in truth:
                            g[u] |= 1 << v
                    red = audit(g, T, I)
                    assert len(red) <= bound
                    ub = len(red)
                    print("  <=", bound, "SAT; exact score", ub, "rows", g,
                          "T,I", T, I, "redundant", red, flush=True)
                else:
                    print("  <=", bound, "unresolved", flush=True)
        print("  proved lower, witnessed upper:", lb, ub, flush=True)
print("elapsed seconds", round(monotonic()-started, 1))
```
