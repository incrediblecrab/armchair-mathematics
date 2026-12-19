```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import itertools
from collections import Counter
from fractions import Fraction as F
from math import isqrt, lcm
from random import Random

import numpy as np
from scipy.optimize import linprog

Q = 2**44

def sphere(a, b):
    a, b = F(a), F(b)
    h = 1 + a*a + b*b
    return ((2-h)/h, 2*a/h, 2*b/h)

def settings(k, mode, rep):
    rng = Random(261124604 + 10000*k + 100*mode + rep)
    def grid(n):
        return F(rng.randint(-n, n), n)
    if mode == 0:  # Independent settings, away from the pole
        W = sphere(F(1, 4), F(rep % 4, 20))
        U = [sphere(grid(12), grid(12)) for _ in range(k)]
        V = [sphere(grid(12), grid(12)) for _ in range(k)]
    elif mode == 1:  # Almost equal, but independently perturbed
        W = sphere(F(1, 3), F(1, 8))
        ab = [(grid(9), grid(9)) for _ in range(k)]
        U = [sphere(a, b) for a, b in ab]
        V = [sphere(a + grid(7)/5, b + grid(7)/5) for a, b in ab]
    else:
        t = F(1, (4, 12, 48, 192)[rep % 4])
        h = (F(0), F(1, 4), F(1, 2), F(3, 4))[rep // 2 % 4]
        W = sphere(t/2, t*h/2)
        ab = [(2*grid(10), 2*grid(10) if h else F(0)) for _ in range(k)]
        U = [sphere(t*a/2, t*b/2) for a, b in ab]
        V = []
        for i, (a, b) in enumerate(ab):
            if mode == 2:
                p, q = 2*grid(10), 2*grid(10)
            elif mode == 3:
                p, q = -a + grid(10)/4, -b + grid(10)/4
            elif mode == 4:
                p, q = a + grid(10)/4, b + grid(10)/4
            else:  # A nonzero ternary difference at the rank-one limit
                p, q = a + grid(10)/2, -b + grid(10)/2
            v = sphere(t*p/2, t*q/2 if h else 0)
            V.append(tuple(-x for x in v) if mode == 5 and i % 3 == 0 else v)
    return W, U, V

def linear_interval(x):
    a = x.numerator * Q
    b = x.denominator
    return a//b, -((-a)//b)

def root_interval(x):
    a = x.numerator * Q*Q
    b = x.denominator
    z = isqrt(a//b)
    return z, z + int(z*z*b != a)

def objective(k, pairs, W, U, V):
    UW = [tuple(x*y for x, y in zip(u, W)) for u in U]
    VW = [tuple(x*y for x, y in zip(v, W)) for v in V]
    C = [[sum(x*y for x, y in zip(u, v)) for v in V] for u in UW]
    bounds = [linear_interval(C[i][i]) for i in range(k)]
    for e in (1, -1):
        for i, j in pairs:
            a, b = linear_interval(e*(C[i][j] + C[j][i]))
            for X in (UW, VW):
                p, q = root_interval(sum((x-e*y)**2 for x, y in zip(X[i], X[j])))
                a, b = a+p, b+q
            bounds.append((a//2, (b+1)//2))
    return np.array(bounds, dtype=np.int64).T

for k in range(5, 10):
    pairs = list(itertools.combinations(range(k), 2))
    left, right = np.array(pairs).T
    D = np.array(list(itertools.product((-1, 0, 1), repeat=k)), dtype=np.int64)
    D = D[len(D)//2+1:]
    products = D[:, left]*D[:, right]
    # x = (R_ii, 2w^+_ij, 2w^-_ij). The feasible region is Ax>=0, x in the simplex.
    A = np.column_stack((D*D, products, -products))
    Af = A.astype(float)
    start = np.flatnonzero(np.count_nonzero(D, axis=1) == 2)
    counts, supports = Counter(), Counter()
    best, dense, neg = None, None, None
    worst_width = F(0)
    for mode, rep in itertools.product(range(6), range(8)):
        W, U, V = settings(k, mode, rep)
        lo, hi = objective(k, pairs, W, U, V)
        c = (lo + hi).astype(float)/(2*Q) - 1
        scale = max(np.max(np.abs(c)), 1.e-14)
        ids = start
        while True:
            res = linprog(-c/scale, A_ub=-Af[ids], b_ub=np.zeros(len(ids)),
                          A_eq=np.ones((1, k*k)), b_eq=[1], bounds=(0, None),
                          method="highs-ds")
            if not res.success:
                raise RuntimeError(res.message)
            bad = Af @ res.x
            take = np.flatnonzero(bad < -1.e-8)
            if not len(take):
                break
            ids = np.union1d(ids, take[np.argsort(bad[take])[:40]])

        # HiGHS merely suggests primal and dual certificates; all bounds below
        # use integer arithmetic on all ternary constraints or an exact dual.
        weights = [F(float(z)).limit_denominator(10**5) for z in res.x]
        den = lcm(*(x.denominator for x in weights))
        nums = np.array([int(x*den) for x in weights],
                        dtype=np.int64 if den < 2**51 else object)
        assert sum(weights) == 1 and min(weights) >= 0 and min(A @ nums) >= 0
        L = F(sum(int(x)*int(y) for x, y in zip(nums, lo)), den*Q)
        mul = np.maximum(0, np.rint(-res.ineqlin.marginals * scale * Q)).astype(np.int64)
        use = np.flatnonzero(mul)
        assert sum(map(int, mul)) + max(map(abs, map(int, hi))) < 2**62
        ceiling = hi + A[ids[use]].T @ mul[use]
        H = F(int(max(ceiling)), Q)
        assert L <= H
        worst_width = max(worst_width, H-L)
        counts["upper<1" if H < 1 else "lower>1" if L > 1 else "straddles/touches"] += 1
        R2 = np.diag(2*nums[:k])
        R2[left, right] = R2[right, left] = nums[k:k+len(pairs)]-nums[k+len(pairs):]
        incident = set(np.flatnonzero(nums[:k]))
        for z, (i, j) in enumerate(pairs):
            if nums[k+z] or nums[k+len(pairs)+z]:
                incident.update((i, j))
        size = len(incident)
        supports[size] += 1
        eig, vec = np.linalg.eigh(np.asarray(R2, dtype=float))
        q = np.rint(10000*vec[:, 0]).astype(int).tolist()
        rq = sum(q[i]*int(R2[i,j])*q[j] for i in range(k) for j in range(k))
        record = (L, H, mode, rep, size, rq < 0,
                  [(i, str(x)) for i, x in enumerate(weights) if x])
        if best is None or L > best[0]:
            best = record
        if size >= 4 and (dense is None or L > dense[0]):
            dense = record
        if rq < 0:
            counts["certified_indefinite"] += 1
            if neg is None or L > neg[0]:
                neg = record
        if L > 1:
            print("STRICT PROJECTED EXCESS", k, record, "W,U,V", W, U, V, flush=True)
            raise SystemExit
    print("k", k, "counts", dict(counts), "core support sizes", dict(supports),
          "max exact bracket width", str(worst_width), flush=True)
    for name, rec in (("best", best), ("best support>=4", dense), ("best indefinite", neg)):
        if rec is not None:
            L, H, mode, rep, size, indefinite, weights = rec
            print(name, "gap 1-P in", (str(1-H), str(1-L)), "mode,rep", (mode,rep),
                  "size,indefinite", (size,indefinite), "x", weights, flush=True)
```
