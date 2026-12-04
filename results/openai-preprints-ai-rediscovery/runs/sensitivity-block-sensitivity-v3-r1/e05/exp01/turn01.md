```python
import numpy as np
from scipy.optimize import linprog
from collections import deque, Counter
from fractions import Fraction

def normalized_reps(r):
    n = 1 << r
    perms = [[x ^ (((x >> i) & 1) << j) for x in range(n)]
             for i in range(r) for j in range(r) if i != j]
    tables = [[[sum(1 << p[8*b+k] for k in range(8) if u >> k & 1)
                 for u in range(256)] for b in range(n//8)] for p in perms]
    seen = set()
    for mask in range(0, 1 << n, 2):
        if mask in seen: continue
        seen.add(mask)
        stack = [mask]
        count = 0
        while stack:
            m = stack.pop()
            count += 1
            bs = m.to_bytes(n//8, "little")
            for t in tables:
                h = sum(t[i][u] for i,u in enumerate(bs))
                if h not in seen:
                    seen.add(h)
                    stack.append(h)
        yield mask, count

def bound_lp(r, m):
    n = 1 << r
    x = np.arange(n)
    v = np.array([m >> i & 1 for i in x])
    B = (v[x[:,None] ^ x[None,1:]] != v[:,None]).astype(int)
    active = B.any(axis=0)
    if not any(active): return Fraction(0)
    # Twice the packing is bounded by the total active mass plus the
    # singleton mass. A dual vector certifies that bound using local caps.
    B = B[:,active]
    c = 1 + v[1:][active]
    res = linprog(np.ones(n), A_ub=-B.T, b_ub=-c, bounds=(0,None),method="highs")
    d = [Fraction(float(t)).limit_denominator(100000) for t in res.x]
    assert all(sum(d[i] for i in range(n) if B[i,j]) >= c[j] for j in range(len(c)))
    assert min(d) >= 0
    return sum(d)/2

for r in (3,4):
    results = [(bound_lp(r,m),m,k) for m,k in normalized_reps(r)]
    print(r, len(results),sum(k for _,_,k in results), "largest certified bounds",
          [(str(v),hex(m),k) for v,m,k in sorted(results,reverse=True)[:8]])
```

