```python
from math import isqrt, ceil
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

Q = 10**8
def divup(a, b):
    return -((-a) // b)

# Sum(d-2) over degrees >=3 is 2c-2+t. Thus Delta <= 200+t
# for c<=100, and t^2<4*Delta gives Delta<=230.
def sqrt_ratio_up(a, b):
    z = isqrt(Q*Q*a // b)
    return z + (z*z*b < Q*Q*a)

# Verify the local deletion obstruction for a cyclic degree-two vertex.
s2 = sqrt_ratio_up(2, 1)
assert 2*(s2-Q) < Q
for d in range(3, 231):
    assert (s2-Q)*Q + (sqrt_ratio_up(d, d-1)-Q)*((d-2)*Q+s2) < Q*Q

@lru_cache(None)
def cost(i, j):
    if i == j:
        return 0
    return divup(Q, i) + divup(Q, j) - 2*isqrt(Q*Q // (i*j))

# Delete all bridges. In a nontrivial remaining component of order s,
# each vertex has k>=2 nonbridge neighbors, total degree d>=3, and s>=k+1.
# Contract each such component to one vertex: the result is a tree.
# Hence the marks 2/s-(d-k) on component vertices, and 2-d elsewhere,
# sum to 2. Replacing s by a known lower bound makes the sum >=2.
buckets = [(3,4), (5,8), (9,16), (17,32), (33,10**9)]

def box(loD, D):
    t = isqrt(4*D-1)
    h0 = max(41, loD-2)
    # y[d]: charge per bridge endpoint; x[group,d]: per nonbridge endpoint.
    # A and L pay for rank and for the contracted-tree identity.
    A, L = 0, 1
    y = {d: 2+d-1 for d in range(1,D+1)}
    x = {(g,d): 2+D+g*(D-2)+d-3
         for g in range(len(buckets)) for d in range(3,D+1)}
    nv = 2+D+len(buckets)*(D-2)
    rows, cols, vals, rhs = [], [], [], []
    def add(terms, b):
        row = len(rhs)
        for col, val in terms:
            rows.append(row); cols.append(col); vals.append(val)
        rhs.append(b)

    for i in range(1,D+1):
        for j in range(i+1,D+1):
            b = -cost(i,j)/Q
            add([(y[i],-1),(y[j],-1)], b)
            if i>=3:
                for g in range(len(buckets)):
                    add([(x[g,i],-1),(x[g,j],-1)], b)
    for d in range(3,D+1):
        add([(y[d],d),(L,2-d),(A,2-d)], 0)
        for g,(lo,hi) in enumerate(buckets):
            km = min(d,hi-1)
            for k in {2, km, max(2,min(km,lo-1))}:
                mark = 2/max(lo,k+1)-(d-k)
                add([(x[g,d],k),(y[d],d-k),(L,mark),(A,2-d)], 0)

    M = coo_matrix((vals,(rows,cols)),shape=(len(rhs),nv)).tocsr()
    obj = np.zeros(nv)
    obj[A], obj[L], obj[y[1]] = 198+t, t-2, t
    bounds = [(0,None)]*nv
    bounds[y[2]] = (0,0)
    # LP only proposes charges; the certificate below uses integers exclusively.
    sol = linprog(obj,A_ub=M,b_ub=rhs,bounds=bounds,method="highs")
    if not sol.success:
        raise RuntimeError(sol.message)
    z = [max(0,ceil(v*Q)+8) for v in sol.x]
    z[y[2]] = 0
    lam = z[L]
    for i in range(1,D+1):
        for j in range(i,D+1):
            assert z[y[i]]+z[y[j]] >= cost(i,j)
            if i>=3:
                assert all(z[x[g,i]]+z[x[g,j]] >= cost(i,j)
                           for g in range(len(buckets)))

    a = 0
    for d in range(3,D+1):
        a = max(a,divup(d*z[y[d]]+(2-d)*lam,d-2))
        for g,(lo,hi) in enumerate(buckets):
            for k in range(2,min(d,hi-1)+1):
                s0 = max(lo,k+1)
                load = k*z[x[g,d]]+(d-k)*(z[y[d]]-lam)
                a = max(a,divup(s0*load+2*lam,s0*(d-2)))
    leaf = z[y[1]]+a+lam
    # Vertex charge plus lambda*mark <= a*(d-2) + leaf*[d=1].
    # Therefore Q*F <= 2*a*(c-1) + leaf*t - 2*lambda.
    def upper(c):
        return 2*a*(c-1)+leaf*t-2*lam
    safe = [c for c in range(81,101) if upper(c)<=Q*h0]
    print(f"Delta={loD}..{D}, t<={t}, h>={h0}, "
          f"(Q*A,Q*B,Q*L)=({a},{leaf},{lam}), "
          f"F81<={upper(81)}/{Q}, F100<={upper(100)}/{Q}, "
          f"excluded through {max(safe,default='none')}", flush=True)

for interval in [(24,42),(43,43),(44,48),(49,56),(57,72),(73,96),(97,123)]:
    box(*interval)

# The supplied global F bound implies F <= t+c-1. Check the tail exactly.
assert all(isqrt(4*d-1)+99 <= d-2 for d in range(124,231))
print("Delta=124..230 excluded by F<=t+c-1; no order or bridge-length cutoff.")
```
