```python
from itertools import combinations_with_replacement
from collections import Counter
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import minimize

def profile(w):
    n = len(w)
    N = 1 << n
    f = [1 if sum((-z if x >> i & 1 else z) for i, z in enumerate(w)) > 0 else -1
         for x in range(N)]
    for i in range(n):
        h = 1 << i
        for b in range(0, N, 2*h):
            for j in range(b, b+h):
                a, c = f[j], f[j+h]
                f[j], f[j+h] = a+c, a-c
    groups = [[i for i in range(n) if w[i] == z] for z in sorted(set(w))]
    groups = [g for g in groups if f[1 << g[0]] != 0]
    v = tuple(Q(sum(f[1 << i] for i in g), N) for g in groups)
    A = {tuple(sum((s >> i) & 1 for i in g) for g in groups)
         for s in range(N) if f[s]}
    A = sorted(a for a in A if not any(a != b and all(x <= y for x,y in zip(a,b))
                                        for b in A))
    return groups, v, A

def upper(v, q):
    if min(q) <= 0:
        return None
    return sum(x*x/y for x,y in zip(v,q))

counts = Counter()
for n in range(4,9):
    for w in combinations_with_replacement(range(1,4), n):
        if sum(w) % 2 == 0:
            continue
        groups, v, A = profile(w)
        qs = list(A)
        qs += [tuple(Q(t*x+(16-t)*y,16) for x,y in zip(a,b))
               for i,a in enumerate(A) for b in A[i+1:] for t in range(1,16)]
        vals = [u for q in qs if (u := upper(v,q)) is not None]
        if vals and min(vals) <= 1:
            counts[n,"excluded_exact"] += 1
            continue
        M, b = np.array(A,dtype=float), np.array(v,dtype=float)
        res = minimize(lambda r: -b@r, np.ones(len(b))/np.sqrt(n),
                       jac=lambda r: -b, bounds=[(0,1)]*len(b),
                       constraints=[dict(type="ineq", fun=lambda r: 1-M@(r*r),
                                         jac=lambda r: -2*M*r)],
                       method="SLSQP", options=dict(ftol=1e-13, maxiter=500))
        r = tuple(Q(max(1, min(999999, int(999999*x))), 1000000) for x in res.x)
        obj = sum(x*y for x,y in zip(v,r))
        mx = max(sum(k*x*x for k,x in zip(a,r)) for a in A)
        hit = obj > 1 and mx < 1
        counts[n, "strict_exact" if hit else "unresolved"] += 1
        print(w, "classes", [w[g[0]] for g in groups], "v", v, "supports", A,
              "r", r, "objective", float(obj), "max cost", float(mx),
              "strict" if hit else "unresolved")
print("counts", sorted(counts.items()))
```
