"""Exact maximum of theta_plus over connected n-vertex graphs with no path on k+1 vertices (Conjecture 1.7, arXiv:2611.22824v1).

f(n,k,d) = max #{v : deg v >= d} over connected graphs on n vertices without a path on k+1 vertices.
For each n: one incremental SAT solver over edge variables; vertex i < h must have degree >= d (switched on by an assumption literal).
Connectivity and P_{k+1}-freeness are added lazily: a disconnected model gets a cut clause per component, a model with a (k+1)-vertex path gets one clause per path found (not all of its edges).
f = largest h that is SAT; the next h is UNSAT, so every value printed as exact is certified by the solver. Values cut off by the time budget are printed as lower bounds.
"""
import sys, time, itertools
from fractions import Fraction as F
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

try:
    from pysat.solvers import Cadical153 as Solver
    SOLVER = "Cadical153"
except Exception:  # pragma: no cover
    from pysat.solvers import Glucose4 as Solver
    SOLVER = "Glucose4"

BUDGET = float(sys.argv[1]) if len(sys.argv) > 1 else 270.0
T0 = time.time()


def B(n, d, k):
    m = (k - 3) // 4
    return F(m * (n - 1), d) + (1 - F(m, d)) * F((n - 1) * m, m + d * (d - 1)) + 2


def find_paths(adj, n, k, limit):
    """Up to `limit` paths on k+1 vertices (as edge tuples), distinct as edge sets."""
    found = []
    seen = set()
    path = []
    onpath = [False] * n

    def dfs(u):
        if len(found) >= limit:
            return
        if len(path) == k + 1:
            es = frozenset((min(a, b), max(a, b)) for a, b in zip(path, path[1:]))
            if es not in seen:
                seen.add(es)
                found.append(es)
            return
        for w in adj[u]:
            if not onpath[w]:
                onpath[w] = True
                path.append(w)
                dfs(w)
                path.pop()
                onpath[w] = False

    for s in range(n):
        onpath[s] = True
        path.append(s)
        dfs(s)
        path.pop()
        onpath[s] = False
        if len(found) >= limit:
            break
    return found


def components(adj, n):
    comp = [-1] * n
    cs = []
    for s in range(n):
        if comp[s] >= 0:
            continue
        c = len(cs)
        comp[s] = c
        st = [s]
        mem = [s]
        while st:
            u = st.pop()
            for w in adj[u]:
                if comp[w] < 0:
                    comp[w] = c
                    st.append(w)
                    mem.append(w)
        cs.append(mem)
    return cs


def solve_n(n, k, d, deadline, hmax=None):
    pool = IDPool()
    E = {}
    for i in range(n):
        for j in range(i + 1, n):
            E[(i, j)] = pool.id(("e", i, j))

    def e(i, j):
        return E[(min(i, j), max(i, j))]

    sel = [pool.id(("s", i)) for i in range(n)]
    s = Solver()
    for i in range(n):
        lits = [e(i, j) for j in range(n) if j != i]
        cnf = CardEnc.atleast(lits=lits, bound=d, vpool=pool, encoding=EncType.seqcounter)
        for cl in cnf.clauses:
            s.add_clause(cl + [-sel[i]])
    # symmetry breaking among the forced-high vertices is not added; correctness does not depend on it
    stats = {"iters": 0, "path_clauses": 0, "cut_clauses": 0}
    best = 0
    witness = None
    exact = True
    h = 1
    if hmax is None:
        hmax = n
    while h <= hmax:
        status = None
        while True:
            if time.time() > deadline:
                status = "timeout"
                break
            stats["iters"] += 1
            ok = s.solve(assumptions=sel[:h])
            if not ok:
                status = "unsat"
                break
            model = set(l for l in s.get_model() if l > 0)
            adj = [[] for _ in range(n)]
            for (i, j), v in E.items():
                if v in model:
                    adj[i].append(j)
                    adj[j].append(i)
            cs = components(adj, n)
            if len(cs) > 1:
                for c in cs:
                    cset = set(c)
                    s.add_clause([e(u, w) for u in c for w in range(n) if w not in cset])
                    stats["cut_clauses"] += 1
                continue
            ps = find_paths(adj, n, k, 400)
            if ps:
                for es in ps:
                    s.add_clause([-e(a, b) for (a, b) in es])
                    stats["path_clauses"] += 1
                continue
            status = "sat"
            witness = [(i, j) for (i, j), v in E.items() if v in model]
            break
        if status == "sat":
            # the witness may have more high-degree vertices than h
            deg = [0] * n
            for i, j in witness:
                deg[i] += 1
                deg[j] += 1
            th = sum(1 for x in deg if x >= d)
            best = max(best, th)
            h = th + 1
            wit_best = witness
            continue
        if status == "unsat":
            break
        exact = False
        break
    s.delete()
    return best, exact, stats, (wit_best if best > 0 else None)


def main():
    plan = [(4, 4, 14), (5, 5, 14), (6, 6, 15), (7, 7, 16), (8, 8, 17), (9, 9, 18), (9, 10, 18), (10, 10, 18)]
    if len(sys.argv) > 2:
        plan = [tuple(int(x) for x in t.split(",")) for t in sys.argv[2].split(";")]
    print(f"solver {SOLVER}, budget {BUDGET:.0f} s")
    print("k | d | n | f = max theta+ | exact? | B(n,d,k) | f >= B (counterexample) | iters | path clauses | seconds | witness degree sequence")
    per = BUDGET / len(plan)
    for (k, d, nmax) in plan:
        stop = min(T0 + BUDGET, time.time() + per)
        for n in range(d + 1, nmax + 1):
            if time.time() > stop:
                print(f"{k} | {d} | {n}.. | not reached (budget)")
                break
            t1 = time.time()
            best, exact, st, wit = solve_n(n, k, d, stop)
            b = B(n, d, k)
            degs = None
            if wit:
                deg = [0] * n
                for i, j in wit:
                    deg[i] += 1
                    deg[j] += 1
                degs = sorted(deg, reverse=True)
            tag = "exact" if exact else "lower bound"
            print(f"{k} | {d} | {n} | {best} | {tag} | {b} = {float(b):.4f} | {best >= b} | {st['iters']} | {st['path_clauses']} | {time.time() - t1:.1f} | {degs}", flush=True)
            if wit and best >= b:
                print(f"    witness edges: {wit}", flush=True)
    print(f"total {time.time() - T0:.1f} s")


main()
