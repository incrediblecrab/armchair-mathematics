```python
from itertools import combinations, permutations, product
from threading import Timer
from time import monotonic
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Minisat22

start = monotonic()
classes = [tuple(range(4*i, 4*i+4)) for i in range(5)]
edges = [(u, v) for u, v in combinations(range(20), 2) if u//4 != v//4]
arc = {}
for h, (u, v) in enumerate(edges, 1):
    arc[u, v], arc[v, u] = h, -h
assert len(edges) == 160
pool = IDPool(start_from=161)
sat = Minisat22()

for u in range(20):
    lits = [arc[u, v] for v in range(20) if v//4 != u//4]
    sat.append_formula(CardEnc.equals(lits, 8, vpool=pool, encoding=EncType.seqcounter).clauses)

# WLOG fix two disjoint directed transversal cycles. At most 20*2*16
# transversals have a source or sink: each product of four neighbor counts
# is <= (8/4)^4. Every other five-vertex tournament has a Hamilton cycle.
# The 1024 transversals partition into 256 groups of four disjoint ones
# (add the same offset mod 4 in all classes). Since 384>256, two coexist.
def cycarcs(order):
    return [arc[u, v] for u, v in zip(order, order[1:] + order[:1])]

for lit in cycarcs([4*i for i in range(5)]):
    sat.add_clause([lit])

def norm(q):
    i = q.index(0)
    return q[i:] + q[:i]

def canonical(q):
    # Rotating class labels preserves the fixed first cycle.
    return min(norm(tuple((v+t) % 5 for v in q)) for t in range(5))

orders = sorted({canonical((0,) + p) for p in permutations(range(1, 5))})
selectors = []
for q in orders:
    sel = pool.id()
    selectors.append(sel)
    for lit in cycarcs([4*i+1 for i in q]):
        sat.add_clause([-sel, lit])
sat.add_clause(selectors)

# Sort the two still-unlabeled vertices of each class by their incoming
# bits from the eight fixed vertices outside the class, lexicographically.
for i in range(5):
    guard = []
    for j in range(5):
        if i == j:
            continue
        for t in (0, 1):
            x, y = (arc[4*j+t, 4*i+s] for s in (2, 3))
            sat.add_clause(guard + [x, -y])
            p = pool.id()
            sat.add_clause(guard + [-x, -y, p])
            sat.add_clause(guard + [x, y, p])
            guard = [-p]

selections = np.array([sum(q, ()) for q in product(*(list(combinations(C, 2)) for C in classes))])
assert selections.shape == (7776, 10)
members = [[j for j in range(9) if m >> j & 1] for m in range(512)]

def graph():
    true = {v for v in sat.get_model() if v > 0}
    A = np.zeros((20, 20), dtype=bool)
    bits = ''.join('1' if h in true else '0' for h in range(1, 161))
    for bit, (u, v) in zip(bits, edges):
        A[(u, v) if bit == '1' else (v, u)] = True
    assert (A.sum(0) == 8).all() and (A.sum(1) == 8).all()
    return A, bits

def count_dp(A):
    counts = []
    for S in np.array_split(selections, 18):
        B = A[S[:, :, None], S[:, None, :]]
        D = np.zeros((512, 9, len(S)), dtype=np.int32)
        for m in range(1, 512):
            for j in members[m]:
                prev = m ^ (1 << j)
                if not prev:
                    D[m, j] = B[:, 0, j+1]
                else:
                    for h in members[prev]:
                        D[m, j] += D[prev, h] * B[:, h+1, j+1]
        counts.append((D[511] * B[:, 1:, 0].T).sum(axis=0, dtype=np.int64))
    return np.concatenate(counts)

def cycles_on(A, S):
    S = tuple(map(int, S))
    def visit(path, left):
        u = path[-1]
        if not left:
            if A[u, path[0]]:
                yield path
            return
        for v in left:
            if A[u, v]:
                yield from visit(path + (v,), left - {v})
    return visit((S[0],), set(S[1:]))

def inspect(label):
    A, bits = graph()
    counts = count_dp(A)
    total = int(counts.sum())
    print(label, "N2", total, "positive_selections", int(np.count_nonzero(counts)),
          "min_max", (int(counts.min()), int(counts.max())), "bits", bits, flush=True)
    if total:
        w = next(cycles_on(A, selections[np.flatnonzero(counts)[0]]))
        assert len(set(w)) == 10 and all(sum(v in C for v in w) == 2 for C in classes)
        print("witness", w, flush=True)
        sat.add_clause([-e for e in cycarcs(w)])
    else:
        independent = sum(1 for S in selections for _ in cycles_on(A, S))
        print("independent_DFS_total", independent, "outdegrees", A.sum(1).tolist(),
              "indegrees", A.sum(0).tolist(), flush=True)
        assert independent == 0
    return A, total

assert sat.solve()
control, control_total = inspect("regular control before path filter")
if control_total:
    digits = list(product(range(4), repeat=4))
    disjoint = [[j for j, u in enumerate(digits) if all(x != y for x, y in zip(t, u))]
                for t in digits]
    violation_pairs = violation_clauses = path_clauses = disjoint_clauses = 0
    control_lits = {arc[u, v] for u, v in arc if control[u, v]}
    for i, C in enumerate(classes):
        others = [j for j in range(5) if j != i]
        Ts = [tuple(4*j+x for j, x in zip(others, t)) for t in digits]
        for a, b in combinations(C, 2):
            f = [pool.id() for _ in Ts]
            g = [pool.id() for _ in Ts]
            cf, cg = set(), set()
            for h, T in enumerate(Ts):
                for p in permutations(T):
                    walk = (a,) + p + (b,)
                    L = [arc[u, v] for u, v in zip(walk, walk[1:])]
                    sat.add_clause([-e for e in L] + [f[h]])
                    sat.add_clause(L + [g[h]])  # the path with every arc reversed
                    path_clauses += 2
                    if all(e in control_lits for e in L):
                        cf.add(h)
                    if all(-e in control_lits for e in L):
                        cg.add(h)
            violations = sum(v in cg for u in cf for v in disjoint[u])
            violation_pairs += int(violations > 0)
            violation_clauses += violations
            for u, row in enumerate(disjoint):
                for v in row:
                    sat.add_clause([-f[u], -g[v]])
            disjoint_clauses += sum(map(len, disjoint))
    assert (path_clauses, disjoint_clauses) == (368640, 622080)
    print("path implications", path_clauses, "disjoint prohibitions", disjoint_clauses,
          "control violating anchor pairs", violation_pairs, "/30",
          "control violating transversal pairs", violation_clauses,
          "second-order representatives", orders, "build seconds", round(monotonic()-start, 2),
          flush=True)

    survivors = 0
    while monotonic() - start < 240:
        timer = Timer(max(0.01, 240 - (monotonic()-start)), sat.interrupt)
        timer.start()
        try:
            status = sat.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            sat.clear_interrupt()
        print("filtered solve", status, "stats", sat.accum_stats(), flush=True)
        if status is not True:
            print("UNSAT for (5,4,2)" if status is False else "UNKNOWN: time limit", flush=True)
            break
        survivors += 1
        if inspect("filtered survivor " + str(survivors))[1] == 0:
            break
    print("filtered survivors examined", survivors, flush=True)
sat.delete()
```
