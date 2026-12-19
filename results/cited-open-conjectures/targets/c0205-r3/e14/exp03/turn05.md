```python
import hashlib
import itertools
import multiprocessing as mp
import threading
import time

from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Glucose3, Minisat22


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


def audit(cnf, deadline):
    # Re-solve the final static CNF with a different solver and check every
    # proof addition by reverse unit propagation. Keeping deleted clauses
    # only strengthens the propagation oracle; no unchecked lemma is added.
    remaining = deadline - time.monotonic()
    if remaining <= 0.1:
        return "audit not run"
    with Glucose3(bootstrap_with=cnf, with_proof=True) as g:
        timer = threading.Timer(min(remaining * 0.65, 16), g.interrupt)
        timer.start()
        try:
            ans = g.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        if ans is None:
            return "audit timeout"
        assert ans is False
        proof = g.get_proof()
    with Minisat22() as oracle:
        for c in cnf:
            if not oracle.add_clause(c, no_return=False):
                return "input unit propagation contradiction"
        checked = 0
        for line in proof:
            if time.monotonic() > deadline:
                return "proof generated; replay timeout"
            if line.startswith("d"):
                continue
            xs = list(map(int, line.split()))
            assert xs and xs[-1] == 0
            c = xs[:-1]
            ok, _ = oracle.propagate(assumptions=[-p for p in c])
            if ok:
                return "non-RUP proof step; not certified by replay"
            checked += 1
            if not oracle.add_clause(c, no_return=False):
                return "RUP verified (%d additions)" % checked
    return "no terminal contradiction in replay"


def run(q, shape):
    stop = time.monotonic() + 283
    n = 16 + q
    V = range(n)
    full = (1 << n) - 1
    mid = {3, 5, 9} if shape == "star" else {3, 6, 12}
    A = {v for v in range(16) if v in mid or v.bit_count() >= 3}
    A.update(range(16, 16 + q // 2))
    fixed = {(u, u | 1 << i) for u in range(16) for i in range(4) if not u & (1 << i)}
    F = sorted((u, v) for u, v in fixed if u not in A and v in A)
    if shape == "star":
        local = [(1, 3), (1, 5), (2, 3), (4, 5)]
    else:
        local = [(1, 3), (2, 3), (2, 6), (4, 6)] + ([(4, 12)] if q == 8 else [])
    assert len(F) == 12 and set(local) <= set(F)
    deletes = [sum(1 << v for v in c) for k in range(3)
               for c in itertools.combinations(V, k)]

    def trial(label, required, typed, route, anchors, separate, budget):
        start = time.monotonic()
        limit = min(stop, start + budget)
        pool = IDPool()
        cnf = []
        add = cnf.append
        opt = {(u, v): pool.id() for u in V for v in V if u != v and max(u, v) >= 16}
        host = sorted(fixed | set(opt))

        def card(xs, op, k):
            if (op == "atleast" and k <= 0) or (op == "atmost" and k >= len(xs)):
                return
            if not 0 <= k <= len(xs):
                add([])
            else:
                cnf.extend(getattr(CardEnc, op)(lits=xs, bound=k, vpool=pool).clauses)

        for v in V:
            for j, low in ((0, v in A), (1, v not in A)):
                # In the relaxed experiment extras are entirely untyped,
                # and even the core's low degrees need only be >=3.
                k = 3 if low or (v >= 16 and not typed) else 4
                k -= sum(e[j] == v for e in fixed)
                card([x for e, x in opt.items() if e[j] == v],
                     "equals" if typed and low else "atleast", k)

        parts = {}
        for e in required:
            u, v = e
            L, S, R = [[pool.id() for _ in V] for h in range(3)]
            for a in V:
                add([L[a], S[a], R[a]])
                add([-L[a], -S[a]])
                add([-L[a], -R[a]])
                add([-S[a], -R[a]])
            add([L[u]])
            add([R[v]])
            card(S, "atmost", 2)
            for x, y in sorted(fixed - {e}):
                add([-L[x], -R[y]])
            for (x, y), z in opt.items():
                add([-L[x], -R[y], -z])
            for (a, b), (L0, R0) in parts.items():
                if a == u:
                    for x in V:
                        add([-R[x], -R0[x]])
                if b == v:
                    for x in V:
                        add([-L[x], -L0[x]])
            parts[e] = L, R

        # Sorting by shore signatures, not by adjacency, only permutes
        # interchangeable extras; no order is imposed on the Boolean core.
        groups = [range(16, 16 + q // 2), range(16 + q // 2, n)] if typed else [range(16, n)]
        for group in groups:
            for a, b in zip(group, list(group)[1:]):
                guard = []
                for L, R in parts.values():
                    for row in (L, R):
                        x, y = row[a], row[b]
                        add(guard + [x, -y])
                        eq = pool.id()
                        add(guard + [x, y, eq])
                        add(guard + [-x, -y, eq])
                        guard = [-eq]

        if route:
            flow = {e: pool.id() for e in host if e[0] != 0 and e[1] != 15}
            for e, f in flow.items():
                if e in opt:
                    add([-f, opt[e]])
            for v in V:
                ins = [f for (x, y), f in flow.items() if y == v]
                outs = [f for (x, y), f in flow.items() if x == v]
                if v == 15:
                    card(outs, "equals", 3)
                elif v == 0:
                    card(ins, "equals", 3)
                else:
                    card(ins, "atmost", 1)
                    card(outs, "atmost", 1)
                    for f in ins:
                        add([-f] + outs)
                    for f in outs:
                        add([-f] + ins)
            for e, (L, R) in parts.items():
                add([-L[15], -R[0], flow[e]])
        if anchors:
            for s in (7, 11, 13, 14, 15):
                for t in (0, 1, 2, 4, 8):
                    flags = []
                    for L, R in parts.values():
                        f = pool.id()
                        add([-L[s], -R[t], f])
                        flags.append(f)
                    card(flags, "atmost", q - 3)

        learned = set()
        result = "TIMEOUT"
        with Minisat22(bootstrap_with=cnf) as sat:
            while time.monotonic() < limit:
                sat.conf_budget(600)
                ans = sat.solve_limited()
                if ans is None:
                    continue
                if not ans:
                    result = "UNSAT"
                    break
                if not separate:
                    result = "SAT relaxation"
                    break
                pos = {p for p in sat.get_model() if p > 0}
                E = fixed | {e for e, z in opt.items() if z in pos}
                rows, cols = [0] * n, [0] * n
                for u, v in E:
                    rows[u] |= 1 << v
                    cols[v] |= 1 << u
                failures = set()
                for S in deletes:
                    live = full ^ S
                    root = (live & -live).bit_length() - 1
                    L = reach(rows, root, live)
                    R = reach(cols, root, live)
                    if L != live:
                        failures.add((L, live ^ L))
                    if R != live:
                        failures.add((live ^ R, R))
                if not failures:
                    for u, v in required:
                        rows[u] ^= 1 << v
                        assert any(not reach(rows, u, full ^ S) & (1 << v)
                                   for S in deletes if not S & ((1 << u) | (1 << v)))
                        rows[u] ^= 1 << v
                    result = "SAT strong"
                    break
                for L, R in sorted(failures):
                    assert L and R and not L & R and (full ^ (L | R)).bit_count() <= 2
                    cross = {(a, b) for a in bits(L) for b in bits(R)}
                    assert not cross & fixed and not cross & E
                    c = tuple(opt[e] for e in sorted(cross) if e in opt)
                    if c not in learned:
                        learned.add(c)
                        add(list(c))
                        sat.add_clause(list(c))
        audit_result = ""
        if result == "UNSAT":
            audit_result = audit(cnf, min(stop, time.monotonic() + 22))
        digest = hashlib.sha256("".join(
            " ".join(map(str, c)) + " 0\n" for c in cnf).encode()).hexdigest()[:16]
        print("TRIAL", (q, shape), label, "required", len(required),
              "typed/flow/anchors/deletion_loop", (typed, route, anchors, separate),
              result, audit_result, "cut_clauses", len(learned), "CNF",
              (pool.top, len(cnf), digest), "seconds", round(time.monotonic() - start, 2),
              flush=True)
        return result

    # First obtain a checked static refutation of the specified case. Then
    # strip assumptions and localize the obstruction; a satisfiable relaxation
    # is not an example in the requested family.
    trial("all", F, True, True, True, True, 24)
    result = trial("all-untyped-static", F, False, False, False, False, 20)
    if result != "UNSAT":
        trial("all-untyped", F, False, True, True, True, 42)
    result = trial("local-untyped-static", local, False, False, False, False, 16)
    if result != "UNSAT":
        result = trial("local-untyped", local, False, True, True, True, 48)
    if result != "UNSAT":
        result = trial("local-typed-static", local, True, False, False, False, 26)
    if result != "UNSAT":
        trial("local-typed", local, True, True, True, True, 58)
    print("END", (q, shape), "local_target", local, flush=True)


if __name__ == "__main__":
    ctx = mp.get_context("fork")
    jobs = [ctx.Process(target=run, args=(q, shape))
            for q in (6, 8) for shape in ("star", "path")]
    for j in jobs:
        j.start()
    for j in jobs:
        j.join()
    assert all(j.exitcode == 0 for j in jobs)
```
