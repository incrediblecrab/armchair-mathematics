```python
from itertools import combinations
from multiprocessing import get_context
import numpy as np
from pysat.solvers import Solver

def run(n, k):
    m = k - 1
    lo, hi = m, n - m - 1  # inclusive frozen interval, zero-based
    core = lambda i: lo <= i <= hi
    assert hi - lo < (k - 1) * m
    ends = [i for i in range(n) if not core(i)]
    edges = list(combinations(range(n), 2))
    eid = lambda i, j: 1 + min(i, j) * n + max(i, j)
    base = {(i, j) for i, j in edges if j - i >= m}

    # Independent counts: exact-length increasing red walks and exact-length
    # inward blue paths. Strict inequalities ensure all vertices are distinct.
    def counts(red):
        R = np.zeros((n, n), dtype=np.int64)
        for i, j in red:
            R[i, j] = 1
        closes = R * np.linalg.matrix_power(R, k - 1)
        B = np.triu(1 - R, 1)
        A, D = B.copy(), B.copy()
        for t in range(2, m + 1):
            X, Y = np.zeros_like(B), np.zeros_like(B)
            for i, j in edges:
                if B[i, j] and j - i >= t:
                    X[i, j] = D[i+1:j, j].sum()
                    Y[i, j] = A[i, i+1:j].sum()
            A, D = X, Y
        return int(closes.sum()), int(A.sum()), int(np.count_nonzero(closes))

    print("START", (n, k), "baseline (MC, AP, distinct MC closers)", counts(base), flush=True)
    s = Solver(name="g4")
    s.set_phases([eid(i, j) if (i, j) in base else -eid(i, j) for i, j in edges])
    forced_red = set()

    # Each red copy has a consecutive run of t frozen vertices. Only its
    # endpoints affect the projected clause. They admit EXACTLY t vertices
    # in an increasing red chain iff their separation is at least (t-1)*m.
    def red_clauses(size):
        for a in range(1, k + 1):
            t = k - a
            if min(a + 1, k) != size:
                continue
            if t == 0:
                segs = [()]
            elif t == 1:
                segs = [(p,) for p in range(lo, hi + 1)]
            else:
                segs = [(p, q) for p in range(lo, hi + 1)
                        for q in range(p + (t - 1) * m, hi + 1)]
            for ext in combinations(ends, a):
                for seg in segs:
                    v = sorted(ext + seg)
                    yield [-eid(i, j) for i, j in zip(v, v[1:] + v[:1])
                           if not (core(i) and core(j))]

    # Blue copies enter the frozen interval only once. If a prefix can be
    # completed entirely there, its clause subsumes all longer extensions.
    def blue_clauses(size):
        def walk(i, j, t, shrink_low, prefix):
            if core(i) and core(j):
                return
            e = eid(i, j)
            if e in forced_red:
                return
            p = prefix + (e,)
            if t == 1:
                done = True
            elif shrink_low:
                done = core(j) and max(i + 1, lo, j - m + 1) <= min(hi, j - t + 1)
            else:
                done = core(i) and max(lo, i + t - 1) <= min(j - 1, hi, i + m - 1)
            if done:
                if len(p) == size:
                    yield p
                return
            if len(p) == size:
                return
            if shrink_low:
                for h in range(i + 1, j - t + 2):
                    yield from walk(h, j, t - 1, False, p)
            else:
                for h in range(i + t - 1, j):
                    yield from walk(i, h, t - 1, True, p)
        for i, j in edges:
            if j - i >= m:
                yield from walk(i, j, m, True, ())

    for size in range(1, k + 1):
        nb = nr = 0
        if size <= m:
            for c in blue_clauses(size):
                s.add_clause(c)
                nb += 1
                if size == 1:
                    forced_red.add(c[0])
        for c in red_clauses(size):
            s.add_clause(c)
            nr += 1
        print("layer", n, size, "added (red,blue)", nr, nb, flush=True)
        if size < 3:
            continue
        if size < k:
            s.conf_budget(5000)
            ok = s.solve_limited()
        else:
            ok = s.solve()
        if ok is False:
            print("RESTRICTED UNSAT", n, k, "already at clause width", size, flush=True)
            return
        if ok is None:
            continue
        pos = set(x for x in s.get_model() if x > 0)
        red = {(i, j) for i, j in edges
               if ((i, j) in base if core(i) and core(j) else eid(i, j) in pos)}
        c = counts(red)
        print("model", n, size, "(MC, AP, distinct MC closers)", c, flush=True)
        if c[:2] == (0, 0):
            flips = sorted((i + 1, j + 1) for i, j in red ^ base)
            print("VERIFIED WITNESS", n, k, "1-based flips from length rule:", flips, flush=True)
            return
        assert size < k, "full formula disagrees with independent verifier"

ctx = get_context("fork")
for n, k in [(28, 6), (39, 7), (27, 6), (38, 7)]:
    p = ctx.Process(target=run, args=(n, k))
    p.start()
    p.join(68)
    if p.is_alive():
        p.terminate()
        p.join()
        print("TIME LIMIT", n, k, flush=True)
    elif p.exitcode:
        print("WORKER ERROR", n, k, p.exitcode, flush=True)
```
