```python
from itertools import combinations, count
from time import monotonic
import numpy as np
from pysat.solvers import Minisat22
from pysat.card import ITotalizer

n = 34
edges = list(combinations(range(n), 2))
E = {ij: v for v, ij in enumerate(edges, 1)}
ids = count(len(E) + 1)
cnf = []

# P[s,i,j] is forced true by any increasing red path of exactly s edges.
P = E
for s in (1, 2, 4):
    Q = {}
    for i, j in edges:
        if j - i < 2*s:
            continue
        z = -E[i, j] if s == 4 else next(ids)
        Q[i, j] = z
        for t in range(i+s, j-s+1):
            cnf.append([-P[i, t], -P[t, j], z])
    P = Q

# U[b,d]: b is not the last blue predecessor of d, and bd is blue.
# L[b,e]: b is not the first blue predecessor of e, and be is blue.
U, L = {}, {}
for b, j in edges:
    if b == 0:
        continue
    L[b, j] = next(ids)
    for a in range(b):
        cnf.append([E[a, j], E[b, j], L[b, j]])
    if b + 1 < j:
        U[b, j] = next(ids)
        for c in range(b+1, j):
            cnf.append([E[b, j], E[c, j], U[b, j]])
for (b, d), u in U.items():
    for e in range(d+1, n):
        cnf.append([-u, -L[b, e]])
top = next(ids) - 1

red_overrides = {(3, 5), (3, 6), (30, 33)}
blue_overrides = {(1, 33), (2, 6), (3, 33)}
def seed(i, j):  # one-based old labels
    return (i, j) in red_overrides or (j-i >= 4 and (i, j) not in blue_overrides)

def fixed(p):
    def old(i):
        return i + 1 - int(i > p)
    return [v if seed(old(i), old(j)) else -v
            for (i, j), v in E.items() if i != p and j != p]

def verify(A):
    m = len(A)
    W = np.linalg.matrix_power(A, 8)
    blue = sum(not (A[a,e] or A[b,e] or A[b,d] or A[c,d])
               for a,b,c,d,e in combinations(range(m), 5))
    return int(W.sum()), int((A*W).sum()), blue

def publish(model, p):
    true = set(x for x in model if x > 0)
    A = np.zeros((n,n), dtype=np.int64)
    for ij, v in E.items():
        A[ij] = v in true
    paths, cycles, blue = verify(A)
    print("34-vertex verification: red MP9, red MC9, blue AP5 =",
          paths, cycles, blue, flush=True)
    assert (cycles, blue) == (0, 0)
    if p is not None:
        print("inserted rank", p+1, "changed old edges (old one-based labels):",
              [(i+1-int(i>p), j+1-int(j>p)) for (i,j),v in E.items()
               if p not in (i,j) and (v in true) != seed(i+1-int(i>p), j+1-int(j>p))])
    S = A + A.T
    print("Full symmetric red adjacency rows, hex, bit j = zero-based column j:")
    print(" ".join(f"{sum(int(x)<<j for j,x in enumerate(row)):09x}" for row in S),
          flush=True)

def main():
    start = monotonic()
    A = np.zeros((33,33), dtype=np.int64)
    for i,j in combinations(range(33), 2):
        A[i,j] = seed(i+1, j+1)
    print("seed (red MP9, red MC9, blue AP5):", verify(A), flush=True)
    assert verify(A) == (16,0,0)
    print("34-vertex base CNF variables, clauses:", top, len(cnf), flush=True)
    old = [fixed(p) for p in range(n)]
    cores, success = [], []
    with Minisat22(bootstrap_with=cnf) as s:
        for p, assumptions in enumerate(old):
            if s.solve(assumptions=assumptions):
                success.append(p+1)
                publish(s.get_model(), p)
            else:
                cores.append(set(s.get_core() or []))
        print("SAT insertion ranks without edits:", success,
              "; UNSAT ranks:", n-len(success), flush=True)
        if success:
            return
        print("initial UNSAT-core sizes by rank:", list(map(len, cores)), flush=True)

        # Pairwise disjoint cores at an insertion rank require distinct old-edge edits.
        lower = []
        for p, first in enumerate(cores):
            removed = set(first)
            k = int(bool(first))
            while first and monotonic()-start < 65:
                remaining = [v for v in old[p] if v not in removed]
                s.set_phases(old[p])
                s.conf_budget(350)
                ans = s.solve_limited(assumptions=remaining)
                if ans is True:
                    print("SAT after freeing", len(removed), "core edges", flush=True)
                    publish(s.get_model(), p)
                    return
                if ans is None:
                    break
                core = set(s.get_core() or [])
                if not core:
                    print("unrestricted UNSAT indicated; proof check required", flush=True)
                    return
                assert core.isdisjoint(removed) and core <= set(remaining)
                removed.update(core)
                k += 1
            lower.append(k)
        print("disjoint-core edit lower bounds by rank:", lower, flush=True)

    # Count edits on the 528 old edges only; all 33 new edges are unrestricted.
    exact = [[] for _ in range(n)]
    for p in range(n):
        if monotonic()-start > 195:
            break
        with ITotalizer(lits=[-v for v in old[p]], ubound=4, top_id=top) as card:
            with Minisat22(bootstrap_with=cnf) as s:
                s.append_formula(card.cnf.clauses)
                s.set_phases(old[p])
                for radius in (1,2,3,4):
                    if radius < lower[p]:
                        exact[p].append((radius, "UNSAT-core"))
                        continue
                    s.conf_budget(1800)
                    ans = s.solve_limited(assumptions=[-card.rhs[radius]])
                    if ans is True:
                        print("SAT at edit radius", radius, flush=True)
                        publish(s.get_model(), p)
                        return
                    exact[p].append((radius, "UNSAT" if ans is False else "UNKNOWN"))
                    if ans is None or monotonic()-start > 195:
                        break
    for radius in (1,2,3,4):
        ruled_out = [p+1 for p in range(n) if lower[p] > radius or
                    any(r >= radius and verdict.startswith("UNSAT") for r,verdict in exact[p])]
        print("radius", radius, "ruled out at ranks", ruled_out, flush=True)

    with Minisat22(bootstrap_with=cnf) as s:
        s.set_phases(old[0])
        ans = None
        while ans is None and monotonic()-start < 255:
            s.conf_budget(1500)
            ans = s.solve_limited()
        if ans is True:
            publish(s.get_model(), None)
        else:
            print("unrestricted:", "UNKNOWN" if ans is None else "UNSAT, needs proof check",
                  s.accum_stats(), flush=True)

main()
```
