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


def reach(rows, root, alive):
    seen = todo = 1 << root
    while todo:
        b = todo & -todo
        todo ^= b
        new = rows[b.bit_length() - 1] & alive & ~seen
        todo |= new
        seen |= new
    return seen


def run(extra, shape):
    start = time.monotonic()
    n = 16 + extra
    V = range(n)
    full = (1 << n) - 1
    tag = (extra, shape)
    mid = {3, 5, 9} if shape == "star" else {3, 6, 12}
    A = {v for v in range(16) if v.bit_count() >= 3 or v in mid}
    A.update(range(16, 16 + extra // 2))
    B = set(V) - A
    fixed = {(u, u | 1 << i) for u in range(16) for i in range(4) if not u & (1 << i)}
    F = sorted((u, v) for u, v in fixed if u in B and v in A)
    assert len(F) == 12
    optional = [(u, v) for u in V for v in V if u != v and max(u, v) >= 16]
    pool = IDPool()
    edge = {e: pool.id() for e in optional}
    sol = Minisat22()
    add = sol.add_clause

    def card(lits, op, k, guard=()):
        if op == "atleast" and k <= 0 or op == "atmost" and k >= len(lits):
            return
        cs = ([[]] if k < 0 or k > len(lits) else
              getattr(CardEnc, op)(lits=lits, bound=k, vpool=pool).clauses)
        for c in cs:
            add(list(guard) + c)

    for v in V:
        for idx, low in ((0, v in A), (1, v in B)):
            count = sum(e[idx] == v for e in fixed)
            card([p for e, p in edge.items() if e[idx] == v],
                 "equals" if low else "atleast", (3 if low else 4) - count)

    # Symmetry only among extras of identical type, using core incidence as key.
    for group in (sorted(A - set(range(16))), sorted(B - set(range(16)))):
        for a, b in zip(group, group[1:]):
            eq = None
            for x, y in ([(edge[a, i], edge[b, i]) for i in range(16)] +
                         [(edge[i, a], edge[i, b]) for i in range(16)]):
                guard = [] if eq is None else [-eq]
                add(guard + [x, -y])
                eq = pool.id()
                add(guard + [x, y, eq])
                add(guard + [-x, -y, eq])

    # No forest condition, no fragment-disjointness lemma, no bypass exclusions
    # from other arcs. A selected cover must have its own sole-crossing partition.
    enable, parts = [], []
    for e in F:
        z = pool.id()
        enable.append(z)
        L, S, R = [[pool.id() for _ in V] for _ in range(3)]
        parts.append((L, R))
        for v in V:
            add([-z, L[v], R[v], S[v]])
            add([-L[v], -R[v]])
            add([-L[v], -S[v]])
            add([-R[v], -S[v]])
            for p in (L[v], S[v], R[v]):
                add([-p, z])
        card(S, "atmost", 2)
        add([-z, L[e[0]]])
        add([-z, R[e[1]]])
        for u, v in fixed - {e}:
            add([-L[u], -R[v]])
        for (u, v), p in edge.items():
            add([-L[u], -R[v], -p])
        # Heavy tail and head require at least one additional vertex on each shore.
        add([-z] + [L[v] for v in V if v != e[0]])
        add([-z] + [R[v] for v in V if v != e[1]])

    # Necessary by three disjoint s->t paths. Each uses an extra; between two
    # successive extras it uses at most one fixed heavy cover.
    for s in (7, 11, 13, 14, 15):
        for t in (0, 1, 2, 4, 8):
            flags = []
            for L, R in parts:
                f = pool.id()
                flags.append(f)
                add([-L[s], -R[t], f])
            card(flags, "atmost", extra - 3)

    targets = {k: pool.id() for k in range(13)}
    for k, z in targets.items():
        card(enable, "atleast", k, [-z])
    deletions = [sum(1 << v for v in S) for k in range(3)
                 for S in itertools.combinations(V, k)]
    cuts_seen = set()
    stats = Counter()
    best = None
    best_masks = None
    core_best = -1
    upper = 12

    def check_model():
        nonlocal best, best_masks, core_best
        pos = set(x for x in sol.get_model() if x > 0)
        E = fixed | {e for e, p in edge.items() if p in pos}
        rows, cols = [0] * n, [0] * n
        for u, v in E:
            rows[u] |= 1 << v
            cols[v] |= 1 << u
        failed = set()
        for S in deletions:
            live = full ^ S
            root = (live & -live).bit_length() - 1
            L = reach(rows, root, live)
            if L != live:
                failed.add((L, live ^ L))
            R = reach(cols, root, live)
            if R != live:
                failed.add((live ^ R, R))
        if failed:
            for L, R in failed:
                c = tuple(edge[u, v] for u in bits(L) for v in bits(R) if (u, v) in edge)
                if c not in cuts_seen:
                    add(list(c))
                    cuts_seen.add(c)
            return False
        stats["strong"] += 1
        H = sorted((u, v) for u, v in E if u in B and v in A)
        critical = set()
        for u, v in H:
            pair = (1 << u) | (1 << v)
            rows[u] ^= 1 << v
            if any(not (reach(rows, u, full ^ S) & (1 << v))
                   for S in deletions if S & pair == 0):
                critical.add((u, v))
            rows[u] ^= 1 << v
        assert all(e in critical for e, z in zip(F, enable) if z in pos)
        score = (len(H) - len(critical), len(H))
        core = len(critical.intersection(F))
        if core > core_best or best is None or score < best:
            print("GRAPH", tag, "fixed_critical", core, "removable/heavy", score,
                  "fixed_witnessed", sorted(critical.intersection(F)), "rows", rows, flush=True)
        core_best = max(core_best, core)
        if best is None or score < best:
            best, best_masks = score, rows[:]
        if score[0] == 0:
            cert = []
            for u, v in sorted(E):
                rows[u] ^= 1 << v
                for S in deletions:
                    if S & ((1 << u) | (1 << v)):
                        continue
                    L = reach(rows, u, full ^ S)
                    if not (L & (1 << v)):
                        R = full ^ (L | S)
                        assert not any(rows[a] & R for a in bits(L))
                        cert.append((u, v, L, S, R))
                        break
                else:
                    raise AssertionError((u, v))
                rows[u] ^= 1 << v
            print("ZERO", tag, rows, cert, flush=True)
        return True

    def decide(k, seconds):
        end = min(start + 289, time.monotonic() + seconds)
        while time.monotonic() < end:
            sol.conf_budget(350)
            ans = sol.solve_limited(assumptions=[targets[k]])
            if ans is False:
                return "UNSAT"
            if ans is True:
                stats["models"] += 1
                if check_model():
                    return "SAT"
        return "TIMEOUT"

    def test(k, seconds):
        nonlocal upper
        ans = decide(k, seconds)
        if ans == "UNSAT":
            upper = min(upper, k - 1)
        assert core_best <= upper
        print("BOUND", tag, "threshold", k, ans, "max_fixed_critical_in",
              (core_best, upper), "seconds", round(time.monotonic() - start, 1), flush=True)

    for k, seconds in [(0, 3), (12, 24), (1, 7), (6, 15), (3, 15), (9, 15)]:
        if core_best < k <= upper:
            test(k, seconds)
    tries = Counter()
    while core_best < upper and time.monotonic() < start + 288 and (best is None or best[0]):
        unresolved = list(range(core_best + 1, upper + 1))
        k = min(unresolved, key=lambda x: (tries[x], abs(2*x - core_best - upper - 1), -x))
        tries[k] += 1
        test(k, min(40, 10 * tries[k]))
    print("END", tag, "max_fixed_critical_in", (core_best, upper),
          "best_removable/heavy", best, "rows", best_masks, "cuts", len(cuts_seen),
          "counts", dict(stats), flush=True)
    sol.delete()


if __name__ == "__main__":
    ctx = mp.get_context("fork")
    jobs = [ctx.Process(target=run, args=(e, s)) for e in (6, 8) for s in ("star", "path")]
    for p in jobs:
        p.start()
    for p in jobs:
        p.join()
    assert all(p.exitcode == 0 for p in jobs)
```
