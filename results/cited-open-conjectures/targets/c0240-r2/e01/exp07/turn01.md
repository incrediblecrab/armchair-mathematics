```python
from bisect import bisect_right
from functools import lru_cache
from itertools import accumulate
from math import comb
from fractions import Fraction
import numpy as np

L = 56
INF = 4096
H = [list(accumulate(comb(i, j) for j in range(i + 1))) for i in range(L + 1)]

@lru_cache(None)
def screen(n, k, m):
    d = n - m
    target = 1 << (n - k)
    first = tuple(bisect_right(H[d], target // h) for h in H[m])
    return first, sum(d + 1 - s for s in first)

def powers(a, b):
    k = a + b
    forbidden = {"1"*a + "0" + "1"*b, "1"*(k + 1)}
    states = sorted({w[:i] for w in forbidden for i in range(len(w))},
                    key=lambda w: (len(w), w))
    idx = {w: i for i, w in enumerate(states)}
    z = len(states)

    def step(w):
        if w in forbidden:
            return z
        while w not in idx:
            w = w[1:]
        return idx[w]

    go0, go1 = ([step(w + bit) for w in states] + [z] for bit in "01")
    D = np.full((z + 1, z), INF, dtype=np.int16)
    np.fill_diagonal(D[:z], 0)
    out = [D[:z]]
    for _ in range(L):
        D = np.minimum(1 + D[go0], D[go1])
        out.append(D[:z])
    return out

def direct_costs(n, B, m):
    translates = [sum(1 << ((i+t) % n) for i in B) for t in range(n)]
    arc = (1 << m) - 1
    costs = [INF] * (m + 1)
    for zeros in range(1 << n):
        if all(zeros & T for T in translates):
            x = (zeros & arc).bit_count()
            costs[x] = min(costs[x], zeros.bit_count() - x)
    costs = list(accumulate(costs, min))
    return [costs[min(2*r, m)] for r in range(m + 1)]

def verify_hit(n, B, m, r, s):
    from pysat.card import CardEnc
    from pysat.formula import IDPool
    from pysat.solvers import Solver
    clauses = [[1 + (i+t) % n for i in B] for t in range(n)]
    pool = IDPool(start_from=n+1)
    for arc, cap in [(list(range(1, m+1)), 2*r),
                     (list(range(m+1, n+1)), 2*s)]:
        if cap < len(arc):
            clauses.extend(CardEnc.atmost(lits=arc, bound=cap, vpool=pool).clauses)
    with Solver(bootstrap_with=clauses) as solver:
        assert not solver.solve(), "Direct translate-hitting SAT test found a bad pair"

counts = [0] * (L + 1)
checks = 0
best = None
for k in range(2, L):
    for b in range(1, k//2 + 1):  # reflection exchanges a and b
        a = k - b
        B = [i for i in range(k + 1) if i != a]
        D = powers(a, b)
        reverse = [A.T.flatten() for A in D]
        for m in range(L//2 + 1):  # rotation exchanges the two arcs
            p = D[m].ravel()
            order = np.argsort(p, kind="stable")
            vals = p[order]
            starts = np.flatnonzero(np.r_[True, vals[1:] != vals[:-1]])
            groups = np.searchsorted(vals[starts], 2*np.arange(m+1), side="right")
            for n in range(max(k+1, 2*m), L+1):
                d = n - m
                first, survivors = screen(n, k, m)
                counts[n] += survivors
                # For each r, minimum second-arc zeros on any closed walk
                # whose first arc uses at most 2r zeros.
                q = np.minimum.reduceat(reverse[d][order], starts)
                q = np.r_[INF, np.minimum.accumulate(q)][groups].tolist()
                if n <= 9:
                    assert q == direct_costs(n, B, m), (n, B, m, q)
                    checks += 1
                for r, (s0, cost) in enumerate(zip(first, q)):
                    if s0 <= d and cost > 2*s0:
                        N = H[m][r] * H[d][s0]
                        verify_hit(n, B, m, r, s0)
                        print("COUNTEREXAMPLE", dict(n=n, B=B, a=a, b=b, m=m,
                              r=r, s=s0, N=N, target=1 << (n-k),
                              min_second_arc_zeros=cost if cost != INF else "infinite",
                              direct_hitting_SAT="UNSAT"), flush=True)
                        raise SystemExit
                    # Strongest valid density relative to the conjecture with
                    # a non-interval pattern and positive, nonvacuous budgets.
                    s = min(d-1, (cost-1)//2)
                    if n >= k+2 and k >= 4 and 0 < r < m and s > 0:
                        N = H[m][r] * H[d][s]
                        score = N << (L-n+k)
                        if best is None or score > best[0]:
                            best = (score, n, a, b, m, r, s, N)
    if k % 16 == 0:
        print("completed |B| through", k, flush=True)

print("NO COUNTEREXAMPLE through n =", L)
print("size-screen survivors, all with bad pairs:", sum(counts))
print("survivors by n band:", [(lo, min(lo+9, L), sum(counts[lo:lo+10]))
                                for lo in range(3, L+1, 10)])
print("profiles cross-checked by enumerating every cyclic zero mask:", checks)
if best:
    score, n, a, b, m, r, s, N = best
    print("best valid ratio with both budgets positive and nonvacuous:",
          Fraction(score, 1 << L), dict(n=n, a=a, b=b, m=m, r=r, s=s,
                                        N=N, target=1 << (n-a-b)))
```
