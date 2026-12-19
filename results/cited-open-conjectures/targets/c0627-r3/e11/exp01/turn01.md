```python
import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"

from functools import lru_cache
from itertools import product
from math import comb
import numpy as np
from scipy.optimize import linprog

# Eisenstein coefficients A+B*w, w^2=-1-w.
@lru_cache(None)
def K(c, i, j):
    if min(i, j) < 0 or i+j > sum(c):
        return (0, 0)
    if not sum(c):
        return (1, 0)
    h = next(t for t in range(3) if c[t])
    p = tuple(x-(t == h) for t, x in enumerate(c))
    def rot(z, k):
        a, b = z
        return ((a,b), (-b,a-b), (b-a,-a))[k % 3]
    terms = (K(p,i,j), rot(K(p,i-1,j),h), rot(K(p,i,j-1),2*h))
    return tuple(map(sum, zip(*terms)))

def model(m):
    ts = [(0,0), (0,1), (1,0), (1,1), (1,2)]
    cs = [(m-i-j,i,j) for i in range(m+1) for j in range(m+1-i)]
    cols = [(h,t,c) for h,t in enumerate(ts) for c in cs
            if h or (c[1] <= c[2] and c[0] != m)]
    groups = np.array([h for h,t,c in cols])
    rows, base, matrix, bad = [], [], [], []
    for b in product(range(3), repeat=3):
        neg = tuple(-x % 3 for x in b)
        for n,i,j in cs:
            if (sum(b)+i+2*j) % 3 or (b,i,j) > (neg,j,i):
                continue
            wt = sum(x != 0 for x in b)+i+j
            if not wt:
                continue
            forbidden = (wt <= 3 or
                         (2 not in b and sum(b)+i+2*j == 21) or
                         (2 not in neg and sum(neg)+j+2*i == 21))
            row = []
            for h,t,c in cols:
                A,B = K(c,i,j)
                phase = (b[1]*t[0]+b[2]*t[1]) % 3
                row.append((2*A-B,-A-B,2*B-A)[phase])
            matrix.append(row)
            base.append(comb(m,i)*comb(m-i,j))
            rows.append((b,i,j))
            bad.append(forbidden)
    return rows, np.array(base), np.array(matrix), np.array(bad), groups

for m,r in [(15,6),(16,7)]:
    rows, base, M, bad, groups = model(m)
    # A row's true dual count is (base+M*x)/3^a.
    # Both signs of forbidden rows; only minus signs of all other rows.
    ix = np.r_[np.arange(len(base)), np.flatnonzero(bad)]
    sign = np.r_[-np.ones(len(base),dtype=int), np.ones(sum(bad),dtype=int)]
    A = np.column_stack((M[ix] * (sign/base[ix])[:,None], -np.ones(len(ix))))
    E = np.column_stack(((groups == np.arange(5)[:,None]).astype(int), np.zeros(5)))
    print("m",m,"profiles",len(groups),"dual rows",len(rows),"forced zero",sum(bad),flush=True)
    for a in range(r,2,-1):
        p = 3**(a-2)
        totals = [(p-1)//2] + [p]*4
        sol = linprog(np.r_[np.zeros(len(groups)),1.], A_ub=A, b_ub=-sign,
                      A_eq=E, b_eq=totals, bounds=(0,None), method="highs-ds",
                      options={"time_limit":22})
        if not sol.success:
            print("a",a,sol.message,flush=True)
            continue
        # The solver only suggests multipliers. Verify separation with integers:
        # for a zero-witness table w*(base+M*x)<=0, whereas its minimum
        # over x>=0 with the five prescribed group totals is computed below.
        mult = np.rint(np.maximum(0,-sol.ineqlin.marginals)*10**13/base[ix]).astype(np.int64)
        w = np.zeros(len(rows),dtype=np.int64)
        np.add.at(w,ix,sign*mult)
        assert np.all(w[~bad] <= 0)
        scores = w @ M
        const = int(w @ base)
        mins = [int(scores[groups == h].min()) for h in range(5)]
        gap = const + sum(n*v for n,v in zip(totals,mins))
        print("a",a,"LP slack",round(sol.fun,9),"exact gap",gap,
              "constant",const,"group minima",mins,"nonzero multipliers",np.count_nonzero(w),flush=True)
        if gap > 0 and a == r and np.count_nonzero(w) <= 35:
            print("certificate (ordered b,i,j,w)",[(rows[k],int(w[k])) for k in np.flatnonzero(w)],flush=True)
```
