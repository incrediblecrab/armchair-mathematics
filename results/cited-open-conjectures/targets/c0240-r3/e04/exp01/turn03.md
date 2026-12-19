```python
import hashlib
import math
import time
from collections import Counter

import numpy as np
import sympy as sp
from scipy.optimize import linprog

start = time.monotonic()

def setup(n):
    U = (1 << n) - 1
    words = np.arange(U + 1, dtype=np.int32)
    canon = words.copy()
    for t in range(1, n):
        canon = np.minimum(canon, ((words << t) & U) | (words >> (n - t)))
    reps, oid = np.unique(canon, return_inverse=True)
    oid = oid.ravel().astype(np.int32)
    sizes = np.array([int(r).bit_count() for r in reps])
    return U, words, canon, reps, oid, sizes

def affine_reps(n, d, canon, reps, sizes):
    x = reps[sizes == d]
    best = x.copy()
    for a in range(2, n):
        if math.gcd(a, n) != 1:
            continue
        y = np.zeros_like(x)
        for i in range(n):
            y |= ((x >> i) & 1) << ((a * i) % n)
        best = np.minimum(best, canon[y])
    return list(map(int, x[x == best]))

def certificate(n, D, U, words, reps, oid):
    pos = [i for i in range(n) if D >> i & 1]
    m = 1 << len(pos)
    pat = np.zeros_like(words)
    for j, i in enumerate(pos):
        pat |= ((words >> i) & 1) << j
    A = np.bincount(oid * m + pat, minlength=len(reps) * m).reshape(-1, m)
    good = np.flatnonzero(A[:, 0] == 0)
    rng = np.random.default_rng((n << 24) + D)
    order = rng.permutation(good)
    for size in sorted({min(x, len(good)) for x in (4*m, 20*m, 100*m, len(good))}):
        js = order[:size]
        P = A[js, 1:].T
        lp = linprog(np.zeros(size), A_eq=P, b_eq=np.ones(m-1),
                     bounds=(0, None), method="highs-ds")
        if not lp.success:
            continue
        selected = js[lp.x > 1e-10]
        M = sp.Matrix(A[selected, 1:].T.tolist())
        solset = sp.linsolve((M, sp.ones(m-1, 1)))
        if solset == sp.EmptySet:
            continue
        sol = next(iter(solset))
        if any(s.free_symbols or s < 0 for s in sol):
            continue
        den = math.lcm(*(int(sp.denom(s)) for s in sol))
        witness = [(0, den)] + sorted(
            (int(reps[j]), int(s * den)) for j, s in zip(selected, sol) if s
        )
        # Independent check: visit every distinct member of each listed orbit.
        bins = [0] * m
        for r, num in witness:
            u = r
            while True:
                v = sum(((u >> i) & 1) << j for j, i in enumerate(pos))
                bins[v] += num
                u = ((u << 1) & U) | (u >> (n-1))
                if u == r:
                    break
        assert bins == [den] * m and witness[0] == (0, den)
        return den, witness
    return None

for n, ds in [(17, (2, 3, 4)), (18, (2, 3, 4, 5)), (19, (2, 3, 4, 5))]:
    U, words, canon, reps, oid, sizes = setup(n)
    for d in ds:
        cases = affine_reps(n, d, canon, reps, sizes)
        if n == 17:
            cases = [D for D in cases if D in (3, 11, 19, 83, 139)]
        fails, stats, digest = [], Counter(), hashlib.sha256()
        for D in cases:
            result = certificate(n, D, U, words, reps, oid)
            if result is None:
                fails.append(D)
            else:
                den, w = result
                stats[len(w)] += 1
                digest.update(repr((n, D, den, w)).encode("ascii") + b"\n")
                if n == 17:
                    print("D mask, denominator, (orbit minimum, numerator):",
                          D, den, w, flush=True)
        print("n,d,certified/total,support histogram,unresolved,witness sha256:",
              n, d, (sum(stats.values()), len(cases)), dict(sorted(stats.items())),
              fails, digest.hexdigest(), flush=True)
        if time.monotonic() - start > 240:
            break
    if time.monotonic() - start > 240:
        break
```
