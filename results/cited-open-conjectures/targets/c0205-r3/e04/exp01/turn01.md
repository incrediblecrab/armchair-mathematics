```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import defaultdict
from threading import Timer
from time import monotonic
from pysat.formula import IDPool
from pysat.card import ITotalizer
from pysat.solvers import Solver

def experiment(size):
    V = tuple(range(9))
    single = tuple(i for i in V if size[i] == 1)
    groups = [tuple(i for i in V if size[i] == s) for s in sorted(set(size))]
    pairs = tuple(permutations(V, 2))
    sp = tuple(permutations(single, 2))

    # Roles 0,1,2 mean high out only, high in only, and high on both sides.
    # All vertices in a fibre have the same role. Count expanded arcs here.
    gaps = defaultdict(list)
    for blocks in product(*(combinations_with_replacement(range(3), len(g)) for g in groups)):
        r = {i: v for g, b in zip(groups, blocks) for i, v in zip(g, b)}
        tail = sum(size[i] for i in V if r[i] != 1)
        head = sum(size[i] for i in V if r[i] != 0)
        both = sum(size[i] for i in V if r[i] == 2)
        need = max(tail, head) + 3 * both
        slots = sum(r[i] != 1 and r[j] != 0 for i, j in sp)
        gaps[sum(r[i] == 2 for i in single)].append(need - slots)
    print("sizes", size, "role orbits", sum(map(len, gaps.values())),
          "minimum heavy-arc deficits by t", [min(gaps[t]) for t in range(6)], flush=True)
    assert all(min(v) > 0 for v in gaps.values())

    # Independently optimize the number of simultaneously critical heavy quotient
    # arcs, allowing OTHER heavy arcs to be noncritical. The twin exchange rule
    # restricts the objective, not the digraph, to the 20 singleton ordered pairs.
    pool = IDPool()
    a = {e: pool.id(("arc", e)) for e in pairs}
    w = {e: pool.id(("want witness", e)) for e in sp}
    cnf = []

    for i in V:
        high = []
        nb = tuple(j for j in V if j != i)
        for out in (True, False):
            H = pool.id(("high", i, out))
            high.append(H)
            x = [a[i,j] if out else a[j,i] for j in nb]
            for mask in range(256):
                chosen = [b for b in range(8) if mask >> b & 1]
                rest = [b for b in range(8) if not (mask >> b & 1)]
                d = sum(size[nb[b]] for b in chosen)
                for k, guard in ((3, []), (4, [-H])):
                    if d < k and all(d + size[nb[b]] >= k for b in rest):
                        cnf.append(guard + [x[b] for b in rest])
                if d >= 4 and all(d - size[nb[b]] < 4 for b in chosen):
                    cnf.append([H] + [-x[b] for b in chosen])
        cnf.append(high)

    ds = [S for k in range(3) for S in combinations(V, k) if sum(size[i] for i in S) <= 2]
    witnesses = defaultdict(list)
    for S in ds:
        R = tuple(i for i in V if i not in S)
        for mask in range(1, (1 << len(R)) - 1):
            U = [i for b, i in enumerate(R) if mask >> b & 1]
            W = [i for b, i in enumerate(R) if not (mask >> b & 1)]
            cross = [(i,j) for i in U for j in W]
            cnf.append([a[e] for e in cross])
            # With singleton endpoints and heavy degrees both sides must have
            # another vertex. A witness of weight <2 would remain a cut after
            # additionally deleting its tail, contradicting strong 3-connectivity.
            if sum(size[i] for i in S) != 2 or len(U) < 2 or len(W) < 2:
                continue
            for e in cross:
                if e in w:
                    z = pool.id()
                    witnesses[e].append(z)
                    cnf.extend([[-z, -a[f]] for f in cross if f != e])
    for (i,j), b in w.items():
        cnf.extend([[-b, a[i,j]], [-b, pool.id(("high", i, True))],
                    [-b, pool.id(("high", j, False))], [-b] + witnesses[i,j]])

    def lex_ge(left, right):
        guard = []
        for u, v in zip(left, right):
            if u == v:
                continue
            cnf.append(guard + [u, -v])
            p = pool.id()
            cnf.extend([guard + [u, v, p], guard + [-u, -v, p]])
            guard = [-p]

    for p in permutations(single):
        ren = dict(zip(single, p))
        lex_ge([w[e] for e in sp], [w[ren[i],ren[j]] for i,j in sp])
    for g in groups:
        if size[g[0]] > 1:
            def key(i):
                return [a[i,j] for j in single] + [a[j,i] for j in single]
            for i,j in zip(g, g[1:]):
                lex_ge(key(i), key(j))

    # Audit each incumbent against the expanded definitions, without using any
    # SAT witness variable: test every deletion set and every heavy quotient arc.
    def audit(Q):
        fibre = [i for i in V for _ in range(size[i])]
        n = len(fibre)
        A = [sum(1 << y for y in range(n) if (fibre[x], fibre[y]) in Q) for x in range(n)]
        B = [sum(1 << x for x in range(n) if A[x] >> y & 1) for y in range(n)]
        assert all(min(A[x].bit_count(), B[x].bit_count()) >= 3 and
                   max(A[x].bit_count(), B[x].bit_count()) >= 4 for x in range(n))
        def reach(rows, x, live, skip=None):
            seen = front = 1 << x
            while front:
                bit = front & -front
                front ^= bit
                u = bit.bit_length() - 1
                row = rows[u]
                if skip and u == skip[0]:
                    row &= ~(1 << skip[1])
                new = row & live & ~seen
                seen |= new
                front |= new
            return seen
        live_sets = [((1 << n)-1) ^ sum(1 << x for x in S)
                     for k in range(3) for S in combinations(range(n), k)]
        for live in live_sets:
            root = (live & -live).bit_length() - 1
            assert reach(A, root, live) == reach(B, root, live) == live
        heavy, crit = [], []
        for i,j in sorted(Q):
            x,y = fibre.index(i),fibre.index(j)
            if min(A[x].bit_count(), B[y].bit_count()) <= 3:
                continue
            heavy.append((i,j))
            if any(not (reach(A, x, live, (x,y)) >> y & 1) for live in live_sets
                   if (live >> x & 1) and (live >> y & 1)):
                crit.append((i,j))
        assert set(crit) <= set(sp)
        return heavy,crit

    with ITotalizer(lits=[-w[e] for e in sp], ubound=19, top_id=pool.top) as tot:
        with Solver(name="g4", bootstrap_with=cnf + tot.cnf.clauses) as sat:
            lo, hi = 0, len(sp)
            unknown = set()
            deadline = monotonic() + 105
            while lo < hi and monotonic() < deadline - 1:
                opts = [b for b in range(lo+1, hi+1) if b not in unknown]
                if not opts:
                    break
                target = 5 if lo == 0 and 5 in opts else min(opts, key=lambda b: abs(b-(lo+hi+1)//2))
                timer = Timer(min(32, deadline-monotonic()), sat.interrupt)
                timer.start()
                try:
                    ok = sat.solve_limited(assumptions=[-tot.rhs[len(sp)-target]], expect_interrupt=True)
                finally:
                    timer.cancel()
                    timer.join()
                    sat.clear_interrupt()
                if ok is None:
                    unknown.add(target)
                    print("target", target, "timed out", flush=True)
                elif not ok:
                    hi = target - 1
                    print("target", target, "UNSAT", flush=True)
                else:
                    model = set(sat.get_model())
                    Q = {e for e in pairs if a[e] in model}
                    heavy, crit = audit(Q)
                    assert len(crit) >= target
                    lo = len(crit)
                    print("target", target, "SAT; heavy quotient arcs", len(heavy),
                          "witnessed", crit, "quotient row masks",
                          [sum(1 << j for j in V if (i,j) in Q) for i in V], flush=True)
            print("simultaneously witnessed maximum interval", (lo, hi), flush=True)

for s in ((2,2,2,2,1,1,1,1,1), (3,2,2,2,1,1,1,1,1)):
    experiment(s)
```
