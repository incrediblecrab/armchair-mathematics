```python
import itertools as it
import math
from collections import Counter, defaultdict
from functools import lru_cache

import numpy as np
from scipy.optimize import minimize

def walsh(a):
    a = np.array(a, dtype=np.int64, copy=True)
    k = 1
    while k < a.shape[-1]:
        v = a.reshape(-1, 2*k)
        l, r = v[:, :k].copy(), v[:, k:].copy()
        v[:, :k], v[:, k:] = l+r, l-r
        k *= 2
    return a

@lru_cache(None)
def opt(b, rows):
    b = np.array(b)
    M = np.array([[int(bool(s & (1 << i))) for i in range(len(b))] for s in rows])
    sol = minimize(lambda x: -b@x, np.full(len(b), 1/math.sqrt(len(b))),
                   jac=lambda x: -b, bounds=[(0,1)]*len(b),
                   constraints=[dict(type='ineq',fun=lambda x: 1-M@(x*x),
                                     jac=lambda x: -2*M*x)],
                   method='SLSQP',options={'ftol':1e-12,'maxiter':150})
    x = sol.x / math.sqrt(max(1, max(M@(sol.x**2))))
    return b@x, tuple(np.round(x,7))

def signature(w, n):
    ids = sorted(range(n), key=lambda i: -abs(w[1<<i]))
    ids = [i for i in ids if w[1<<i]]
    b = tuple(abs(int(w[1<<i]))/2**(n-1) for i in ids)
    rows = {sum(1<<j for j,i in enumerate(ids) if s>>i&1)
            for s in np.flatnonzero(w)}
    rows = tuple(sorted(s for s in rows if not any(s!=t and s&t==s for t in rows)))
    return b, rows

n = 5
N = 2**(n-1)
tab = (1-2*((np.arange(2**N)[:,None]>>np.arange(N))&1))
W = walsh(tab)
W = W[W[:,-1]==0]
lift = np.array([s if s.bit_count()%2 else s+N for s in range(N)])
freq = Counter()
for row in W:
    w = np.zeros(2*N,dtype=int)
    w[lift] = row
    freq[signature(w,n)] += 1
best = {}
for (b, rows), count in freq.items():
    if len(b)>1:
        val, x = opt(b,rows)
        k = len(b)
        if k not in best or val>best[k][0]:
            best[k] = (round(val,10),b,rows,x)
print("Odd cubics on five inputs:",len(W),"tables;",len(freq),"signatures")
print("Best nondictators by number of active singletons:")
for k in sorted(best): print(k,best[k])

groups = Counter(tuple(row[s] for s in range(16) if s.bit_count()==3) for row in W)
print("Pairs for all cubic five-input slices:",sum(v*v for v in groups.values()))

# z plus three cyclic triples. The two maximal constraints after averaging
# weights within the cyclic symmetry group are h²+4v²≤1 and 5v²≤1.
v = 27/(2*math.sqrt(925))
h = 14/math.sqrt(925)
print("Ten-bit quintic:", (7*h+27*v)/16, "weights", h,v,
      "squared loads",h*h+4*v*v,5*v*v)
```
