```python
import itertools
from collections import Counter
from fractions import Fraction
from functools import reduce
from math import gcd, lcm

import numpy as np
from scipy.optimize import linprog

def residual(a):
    a = a.astype(int)
    second = (a @ a > 0) & (a == 0) & ~np.eye(len(a), dtype=bool)
    return a - second.astype(int)

def pooled_system(a):
    n = len(a)
    m = residual(a)
    k = n * (n - 1)
    # Column (z,i): mass at i in the certificate for G-z, i != z.
    # First k inequalities certify deletions; last n certify the pool.
    b = np.zeros((k + n, k), dtype=int)
    for z in range(n):
        keep = [i for i in range(n) if i != z]
        s = slice(z * (n - 1), (z + 1) * (n - 1))
        b[s, s] = residual(a[np.ix_(keep, keep)]).T
        b[k:, s] = m[keep, :].T
    return b

def integer_witness(x, check):
    for bound in (100, 10000, 1000000, 100000000):
        f = [Fraction(float(t)).limit_denominator(bound) for t in x]
        d = lcm(*(t.denominator for t in f))
        v = [int(t * d) for t in f]
        g = reduce(gcd, v, 0)
        if g:
            v = np.array([t // g for t in v], dtype=object)
            if min(v) >= 0 and check(v):
                return v
    raise ArithmeticError("LP output did not yield an exact witness")

def alternative(b):
    h, k = b.shape
    exact = b.astype(object)
    p = linprog(np.zeros(k), A_ub=b, b_ub=np.zeros(h),
                A_eq=np.ones((1, k)), b_eq=[1], bounds=(0, None), method="highs")
    if p.success:
        v = integer_witness(p.x, lambda v: sum(v) > 0 and max(exact @ v) <= 0)
        return "feasible", v
    assert p.status == 2, p.message
    # q >= 0, B^T q >= 1 rules out any nonzero x >= 0 with Bx <= 0.
    d = linprog(np.ones(h), A_ub=-b.T, b_ub=-np.ones(k),
                bounds=(0, None), method="highs")
    assert d.success, d.message
    q = integer_witness(d.x, lambda q: min(exact.T @ q) > 0)
    return "infeasible", q

def strong(a):
    reach = (a != 0) | np.eye(len(a), dtype=bool)
    for i in range(len(a)):
        reach |= reach[:, [i]] & reach[[i], :]
    return bool(reach.all())

def representatives5():
    n = 5
    pairs = list(itertools.combinations(range(n), 2))
    perms = [np.ix_(p, p) for p in itertools.permutations(range(n))]
    seen, reps = set(), []
    for digits in itertools.product(range(3), repeat=len(pairs)):
        a = np.zeros((n, n), dtype=np.int8)
        for (i, j), t in zip(pairs, digits):
            if t == 1:
                a[i, j] = 1
            elif t == 2:
                a[j, i] = 1
        if a.tobytes() in seen:
            continue
        seen.update(a[p].tobytes() for p in perms)
        if strong(a):
            reps.append(a)
    assert len(seen) == 3**10 and len(reps) == 76
    return sorted(reps, key=lambda a: (int(a.sum()), a.tobytes()))

counts = Counter()
failures = []
for a in representatives5():
    b = pooled_system(a)
    status, witness = alternative(b)
    counts[int(a.sum()), status] += 1
    if status == "infeasible":
        failures.append((a, b, witness))

print("arcs, exactly feasible, exactly infeasible")
for e in sorted({e for e, _ in counts}):
    print(e, counts[e, "feasible"], counts[e, "infeasible"])
if failures:
    a, b, q = failures[0]
    m = residual(a)
    status, y = alternative(m.T)
    assert status == "feasible"
    print("Smallest failing example by arc count; arcs:", np.argwhere(a).tolist())
    print("Standalone y:", y.tolist(), "y^T M:", (y @ m).tolist())
    print("Dual deletion-column weights (omit z in row z):", q[:-5].reshape(5, 4).tolist())
    print("Dual restored-column weights:", q[-5:].tolist())
    print("B^T q in (z,i) order:", (b.T @ q).reshape(5, 4).tolist())
```
