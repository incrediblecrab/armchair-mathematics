```python
from functools import cache
from math import comb
from fractions import Fraction
from itertools import combinations
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

def C(k):
    return comb(2*k, k) // (k+1)

def test(n):
    full = (1 << n) - 1
    def rot(a, k):
        return ((a << k) & full) | (a >> (n-k))
    def rep(a):
        b = sum(((a >> i) & 1) << (n-1-i) for i in range(n))
        return min(rot(x, k) for x in (a, b) for k in range(n))

    # Superset Möbius inversion of the exact completion counts.
    w = [0 if a & rot(a, 1) else C(n-a.bit_count()-2) for a in range(full+1)]
    for i in range(n):
        bit = 1 << i
        for a in range(full+1):
            if not (a & bit):
                w[a] -= w[a | bit]
    masks = [a for a in range(full+1) if w[a]]
    star = C(n-3)
    assert min(w) == 0 and sum(w) == C(n-2)
    assert all(sum(w[a] for a in masks if a & (1 << i)) == star for i in range(n))
    pairs = [(1 << i) | (1 << ((i+2) % n)) for i in range(n)]
    print("n", n, "binary variables", len(masks),
          "disjoint-mask exclusions", sum(not (a & b) for a,b in combinations(masks,2)),
          "distance-two clause widths", [sum(a & p == p for a in masks) for p in pairs],
          "target", star+1, flush=True)

    # Root bound for the binary feasibility problem: for every partition P of
    # the ears into positive masks, sum(x[A] for A in P) <= 1. Try to combine
    # these implied inequalities to certify the target impossible, even
    # before imposing the distance-two clauses. Failure to combine is NOT
    # an infeasibility or feasibility result for the binary problem.
    reps = sorted({rep(a) for a in masks})
    idx = {a: reps.index(rep(a)) for a in masks}
    demand = [0]*len(reps)
    for a in masks:
        demand[idx[a]] += w[a]
    starts = [[a for a in masks if (a & -a) == 1 << i] for i in range(n)]

    @cache
    def profiles(rem):
        if not rem:
            return {()}
        out = set()
        for a in starts[(rem & -rem).bit_length()-1]:
            if a & rem == a:
                for t in profiles(rem ^ a):
                    out.add(tuple(sorted((idx[a],) + t)))
        return out

    cols = sorted(profiles(full))
    profiles.cache_clear()
    rows, js = [], []
    for j, t in enumerate(cols):
        rows.extend(t)
        js.extend([j]*len(t))
    A = csc_matrix((np.ones(len(rows)), (rows, js)), shape=(len(reps),len(cols)))
    A.sum_duplicates()
    res = linprog(np.zeros(len(cols)), A_eq=A, b_eq=demand,
                  bounds=(0,None), method="highs-ds")
    print("partition profiles", len(cols), "LP status", res.message, flush=True)
    if not res.success:
        return

    # Discard floating-point coefficients. Solve on the proposed support
    # afresh over Q, and check every coefficient, demand, and the final bound.
    J = np.flatnonzero(res.x > 1e-8).tolist()
    B = sp.Matrix([[cols[j].count(i) for j in J] for i in range(len(reps))])
    d = sp.Matrix(demand)
    q, params = B.gauss_jordan_solve(d)
    if len(params):
        q = q.subs({p:0 for p in params})
    assert B*q == d and all(v >= 0 for v in q)
    assert sum(q) == star
    # Average each profile inequality over all dihedral images of a realizing
    # partition. Demand equality then gives coefficient exactly w[a] on x[a].
    print("EXACT INFEASIBLE: bound", sum(q), "target", star+1,
          "certificate (orbit representatives of partition blocks : multiplier)")
    print("; ".join(",".join(str(reps[i]) for i in cols[j])+":"+str(v)
                    for j,v in zip(J,q) if v), flush=True)

for n in range(10,14):
    test(n)
```
