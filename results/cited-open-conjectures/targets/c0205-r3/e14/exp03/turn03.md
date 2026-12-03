```python
import itertools
import multiprocessing as mp
import time
from collections import Counter

from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Minisat22


def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b


def reach(rows, u, alive):
    seen = todo = 1 << u
    while todo:
        b = todo & -todo
        todo ^= b
        nxt = rows[b.bit_length() - 1] & alive & ~seen
        todo |= nxt
        seen |= nxt
    return seen


def run(extra, shape):
    start = time.monotonic()
    stop = start + 287
    tag = (extra, shape)
    n = 16 + extra
    V = range(n)
    full = (1 << n) - 1
    mid = {3, 5, 9} if shape == "star" else {3, 6, 12}
    A = {v for v in range(16) if v.bit_count() >= 3 or v in mid}
    A.update(range(16, 16 + extra // 2))
    B = set(V) - A
    fixed = {(u, u | (1 << i)) for u in range(16) for i in range(4)
             if not (u >> i) & 1}
    F = sorted((u, v) for u, v in fixed if u in B and v in A)
    index = {e: i for i, e in enumerate(F)}
    assert len(F) == 12
    allF = (1 << len(F)) - 1

    # Genuine template symmetries, including order reversal only when it
    # exchanges the prescribed degree types. Extras have equal type counts.
    sym = set()
    for perm in itertools.permutations(range(4)):
        for rev in (0, 1):
            p = [(15 if rev else 0) ^ sum(1 << perm[i] for i in bits(v))
                 for v in range(16)]
            if any(((v in A) ^ (p[v] in A)) != rev for v in range(16)):
                continue
            image = lambda u, v: (p[v], p[u]) if rev else (p[u], p[v])
            assert {image(*e) for e in fixed} == fixed
            sym.add(tuple(index[image(*e)] for e in F))

    def orbit(mask):
        return {sum(1 << p[i] for i in bits(mask)) for p in sym}

    reps = {k: [] for k in range(13)}
    for mask in range(allF + 1):
        if min(orbit(mask)) == mask:
            reps[mask.bit_count()].append(mask)

    pool = IDPool()
    sat = Minisat22()
    add = sat.add_clause

    def card(xs, op, k):
        if (op == "atleast" and k <= 0) or (op == "atmost" and k >= len(xs)):
            return
        if not 0 <= k <= len(xs):
            add([])
        else:
            sat.append_formula(getattr(CardEnc, op)(lits=xs, bound=k, vpool=pool).clauses)

    opt = {(u, v): pool.id() for u in V for v in V if u != v and max(u, v) >= 16}
    host = fixed | set(opt)
    for v in V:
        for i, low in ((0, v in A), (1, v in B)):
            c = sum(e[i] == v for e in fixed)
            card([p for e, p in opt.items() if e[i] == v],
                 "equals" if low else "atleast", (3 if low else 4) - c)

    for grp in [sorted(A - set(range(16))), sorted(B - set(range(16)))]:
        for a, b in zip(grp, grp[1:]):
            guard = []
            for x, y in ([(opt[a, i], opt[b, i]) for i in range(16)] +
                         [(opt[i, a], opt[i, b]) for i in range(16)]):
                add(guard + [x, -y])
                eq = pool.id()
                add(guard + [x, y, eq])
                add(guard + [-x, -y, eq])
                guard = [-eq]

    # One shared, integral three-path flow. Conservation and unit internal
    # vertex capacity permit extra disjoint cycles, which do not affect soundness.
    flow = {e: pool.id() for e in sorted(host) if e[0] != 0 and e[1] != 15}
    for e, f in flow.items():
        if e in opt:
            add([-f, opt[e]])
    for v in V:
        ins = [f for (a, b), f in flow.items() if b == v]
        outs = [f for (a, b), f in flow.items() if a == v]
        if v == 0:
            card(ins, "equals", 3)
        elif v == 15:
            card(outs, "equals", 3)
        else:
            card(ins, "atmost", 1)
            card(outs, "atmost", 1)
            for f in ins:
                add([-f] + outs)
            for f in outs:
                add([-f] + ins)

    # No forest condition, no optional-arc criticality, no bypass clauses.
    # Shared-head disjointness holds even for a partially critical graph:
    # in D-y two tail shores have out-boundaries <=2. Their union omits
    # at least two other in-neighbors of y, so its boundary is >=2.
    # A nonempty intersection has no arc to y, so its boundary is >=3
    # by strong 3-connectivity of D. This contradicts submodularity.
    Z = [pool.id() for e in F]
    parts = []
    for i, (x, y) in enumerate(F):
        z = Z[i]
        L, S, R = [[pool.id() for v in V] for j in range(3)]
        for v in V:
            add([-z, L[v], R[v], S[v]])
            add([-L[v], -R[v]])
            add([-L[v], -S[v]])
            add([-R[v], -S[v]])
            for f in (L[v], R[v], S[v]):
                add([-f, z])
        card(S, "atmost", 2)
        add([-z, L[x]])
        add([-z, R[y]])
        add([-z] + [L[v] for v in V if v != x])
        add([-z] + [R[v] for v in V if v != y])
        for a, b in fixed - {(x, y)}:
            add([-L[a], -R[b]])
        for (a, b), p in opt.items():
            add([-L[a], -R[b], -p])
        for j, (L0, R0) in enumerate(parts):
            if F[j][0] == x:
                for v in V:
                    add([-R[v], -R0[v]])
            if F[j][1] == y:
                for v in V:
                    add([-L[v], -L0[v]])
        parts.append((L, R))
        add([-L[15], -R[0], flow[x, y]])

    for s in (7, 11, 13, 14, 15):
        for t in (0, 1, 2, 4, 8):
            flags = []
            for L, R in parts:
                f = pool.id()
                flags.append(f)
                add([-L[s], -R[t], f])
            card(flags, "atmost", extra - 3)

    deletions = [sum(1 << v for v in c) for k in range(3)
                 for c in itertools.combinations(V, k)]
    cuts_seen = set()
    impossible = set()
    feasible = set()
    counts = Counter()
    best = None
    bestmask = 0

    def obstructed(m):
        return any(m & c == c for c in impossible)

    def verify():
        nonlocal best, bestmask
        pos = set(v for v in sat.get_model() if v > 0)
        E = fixed | {e for e, p in opt.items() if p in pos}
        rows, cols = [0] * n, [0] * n
        for u, v in E:
            rows[u] |= 1 << v
            cols[v] |= 1 << u
        failed = set()
        for S in deletions:
            live = full ^ S
            root = (live & -live).bit_length() - 1
            L = reach(rows, root, live)
            R = reach(cols, root, live)
            if L != live:
                failed.add((L, live ^ L))
            if R != live:
                failed.add((live ^ R, R))
        if failed:
            for L, R in failed:
                c = tuple(opt[a, b] for a in bits(L) for b in bits(R) if (a, b) in opt)
                if c not in cuts_seen:
                    assert not any((a, b) in fixed for a in bits(L) for b in bits(R))
                    cuts_seen.add(c)
                    add(list(c))
            return False
        counts["strong"] += 1
        H = sorted((u, v) for u, v in E if u in B and v in A)
        critical = set()
        for u, v in H:
            pair = (1 << u) | (1 << v)
            rows[u] ^= 1 << v
            if any(not reach(rows, u, full ^ S) & (1 << v)
                   for S in deletions if not S & pair):
                critical.add((u, v))
            rows[u] ^= 1 << v
        m = sum(1 << i for i, e in enumerate(F) if e in critical)
        assert all(m & (1 << i) for i, z in enumerate(Z) if z in pos)
        feasible.update(orbit(m))
        score = len(H) - len(critical), len(H)
        if best is None or score < best or m.bit_count() > bestmask.bit_count():
            print("GRAPH", tag, "fixed_critical", m.bit_count(), "mask", m,
                  "removable/heavy", score, "rows", rows, flush=True)
        if best is None or score < best:
            best = score
        if m.bit_count() > bestmask.bit_count():
            bestmask = m
        if score[0] == 0:
            cert = []
            for u, v in sorted(E):
                rows[u] ^= 1 << v
                for S in deletions:
                    if S & ((1 << u) | (1 << v)):
                        continue
                    L = reach(rows, u, full ^ S)
                    R = full ^ (L | S)
                    if R & (1 << v):
                        assert not any(rows[a] & R for a in bits(L))
                        cert.append((u, v, L, S, R))
                        break
                else:
                    raise AssertionError((u, v))
                rows[u] ^= 1 << v
            print("ZERO", tag, rows, cert, flush=True)
        return True

    def test(m, seconds):
        if obstructed(m):
            return "UNSAT"
        if any(m & q == m for q in feasible):
            return "SAT"
        assumptions = [Z[i] for i in bits(m)]
        deadline = min(stop, time.monotonic() + seconds)
        while time.monotonic() < deadline:
            sat.conf_budget(450)
            ans = sat.solve_limited(assumptions=assumptions)
            if ans is False:
                core = sat.get_core() or []
                c = sum(1 << Z.index(z) for z in core)
                assert c & m == c and c
                impossible.update(orbit(c))
                assert not any(obstructed(q) for q in feasible)
                counts["unsat_decisions"] += 1
                return "UNSAT"
            if ans is True:
                counts["models"] += 1
                if verify():
                    return "SAT"
        return "TIMEOUT"

    sat.set_phases([-z for z in Z])
    test(0, 3)
    print("ALL12", tag, test(allF, 30), "orbits", len(sym), flush=True)

    # Descend by threshold, proving it impossible only when all its subsets
    # up to genuine template symmetry are excluded. Reuse smaller UNSAT cores.
    upper = 12
    visits = Counter()
    while time.monotonic() < stop - 0.5 and (best is None or best[0]):
        while upper > 0 and all(obstructed(m) for m in reps[upper]):
            upper -= 1
            print("PROVED", tag, "at_most_fixed_critical", upper,
                  "seconds", round(time.monotonic() - start, 1), flush=True)
        if bestmask.bit_count() == upper:
            break
        options = [m for k in range(max(1, bestmask.bit_count() + 1), upper + 1)
                   for m in reps[k] if not obstructed(m)]
        if not options:
            break
        def priority(m):
            k = m.bit_count()
            weight = 0 if k == upper else (2 if k == upper - 1 else 5 + upper - k)
            return (3 * visits[m] + weight, len(reps[k]), m)
        m = min(options, key=priority)
        visits[m] += 1
        test(m, min(18, 2 + 2 * visits[m]))
    while upper > 0 and all(obstructed(m) for m in reps[upper]):
        upper -= 1
    minimal = sorted(m for m in impossible if not any(
        c != m and c & m == c for c in impossible))
    print("END", tag, "fixed_critical_interval", (bestmask.bit_count(), upper),
          "best_removable/heavy", best, "orbits_of_min_obstructions",
          [(m, [F[i] for i in bits(m)]) for m in minimal if m == min(orbit(m))][:10],
          "cuts", len(cuts_seen), "counts", dict(counts), flush=True)
    sat.delete()


if __name__ == "__main__":
    ctx = mp.get_context("fork")
    jobs = [ctx.Process(target=run, args=(q, s)) for q in (6, 8) for s in ("star", "path")]
    for j in jobs:
        j.start()
    for j in jobs:
        j.join()
    assert all(j.exitcode == 0 for j in jobs)
```
