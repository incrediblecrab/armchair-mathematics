```python
from itertools import combinations, permutations, product
from collections import Counter
from math import lcm
import numpy as np
import sympy as sp

def exact_fallback(M):
    n = len(M)
    B = sp.Matrix(M.tolist())
    # Normalize a dual certificate by sum(y) = 1. The feasible region
    # is compact, so if nonempty it has a vertex.
    D = sp.eye(n).col_join(-B.T)
    for J in combinations(range(2*n), n-1):
        H = sp.ones(1, n).col_join(D.extract(J, range(n)))
        if H.det() == 0:
            continue
        y = H.inv()[:, 0]
        if all(t >= 0 for t in D*y):
            s = lcm(*(int(t.q) for t in y))
            return "dual", np.array([int(s*t) for t in y])
    # If primal feasible, minimizing sum(x) gives a nonempty compact
    # optimal face, hence a vertex with n independent tight constraints.
    D = sp.eye(n).col_join(B)
    for J in combinations(range(2*n), n):
        H = D.extract(J, range(n))
        if H.det() == 0:
            continue
        x = H.inv()*sp.ones(n, 1)
        if all(t >= 1 for t in D*x):
            s = lcm(*(int(t.q) for t in x))
            return "primal", np.array([int(s*t) for t in x])
    raise AssertionError("Neither alternative found")

for n in range(1, 6):
    pairs = list(combinations(range(n), 2))
    i = np.array([a for a,b in pairs], dtype=int)
    j = np.array([b for a,b in pairs], dtype=int)
    powers = 3**np.arange(len(pairs), dtype=int)
    p = np.array(list(permutations(range(n))))
    pi, pj = p[:, i], p[:, j]
    Y = np.array(sorted(product(range(2), repeat=n), key=sum)[1:])
    seen = set()
    classes = labeled = 0
    binary_support = Counter()
    exceptions = []
    for code in range(3**len(pairs)):
        if code in seen:
            continue
        digits = (code//powers) % 3
        A = np.zeros((n,n), dtype=int)
        A[i,j], A[j,i] = digits == 1, digits == 2
        orbit = set(((A[pi,pj] + 2*A[pj,pi]) @ powers).tolist())
        assert code in orbit and seen.isdisjoint(orbit)
        seen.update(orbit)

        reach = np.eye(n, dtype=bool) | (A != 0)
        for k in range(n):
            reach |= reach[:,k:k+1] & reach[k:k+1,:]
        if not reach.all():
            continue
        classes += 1
        labeled += len(orbit)

        S = (A@A > 0) & (A == 0) & ~np.eye(n, dtype=bool)
        M = A - S.astype(int)
        hits = np.flatnonzero((Y@M <= 0).all(axis=1))
        if len(hits):
            kind, z = "dual", Y[hits[0]]
            binary_support[int(z.sum())] += 1
        else:
            kind, z = exact_fallback(M)
            exceptions.append((code, kind, z.tolist()))
        if kind == "dual":
            assert (z >= 0).all() and z.sum() > 0 and (z@M <= 0).all()
        else:
            assert (z >= 1).all() and (M@z >= 1).all()
    assert len(seen) == 3**len(pairs)
    print(f"n={n}: strongly connected classes={classes}, labeled={labeled}, "
          f"least binary dual support={dict(sorted(binary_support.items()))}, "
          f"nonbinary or primal={exceptions}")
```
