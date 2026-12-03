```python
from itertools import product, permutations
from math import comb, prod, isqrt, gcd
from functools import reduce
from collections import Counter
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint

# Relax only by averaging over permutations of the five blocks. Keep both
# the integer counts in each input orbit and the 1/64 Fourier granularity.
m = 3
q = 5
N = m*q
D = 7
pts = list(product(range(m+1), repeat=q))
sizes = Counter(tuple(sorted(u)) for u in pts)
lo = [p for p in sorted(sizes) if 2*sum(p)<N]
rs = [p for p in sorted(sizes) if sum(p)%2]
small = [r for r in rs if sum(r)<=D]
w = lambda p: prod(comb(m,j) for j in p)
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
K = [[sum((-1)**i*C(s,i)*C(m-s,j-i) for i in range(m+1))
      for j in range(m+1)] for s in range(m+1)]
L = len(lo)
H = len(small)
nvar = L+H
M = [sizes[p] for p in lo]
A = {}
for r in rs:
    orb = set(permutations(r))
    A[r] = [sum(prod(K[s][j] for s,j in zip(t,p)) for t in orb) for p in lo]

eq = []
rhs = []
for r in rs:
    # f contributes M - 2*negativeCount from each orbit on the majority-positive side.
    row = [2*v for v in A[r]] + [256*int(r==t) for t in small]
    target = sum(v*s for v,s in zip(A[r],M))
    g = reduce(gcd, row+[target])
    eq.append([v//g for v in row])
    rhs.append(target//g)

# Parseval gives w(r)*h(r)^2 <= 4096 * orbitSize(r) by Cauchy-Schwarz.
hb = [isqrt((4096*sizes[r])//w(r)) for r in small]
obj = np.zeros(nvar)
obj[L + small.index((0,0,0,0,1))] = -1
bounds = Bounds([0]*L+[-h for h in hb],M+hb)
con = LinearConstraint(eq,rhs,rhs)
res = milp(obj, integrality=np.ones(nvar), bounds=bounds, constraints=con,
           options={"time_limit":185,"mip_rel_gap":0.0})
print("orbit relaxation", L, H, res.message)
print("upper bound on h1", -res.mip_dual_bound if res.mip_dual_bound is not None else None)
if res.x is not None:
    sol = np.rint(res.x).astype(int).tolist()
    h1 = -int(obj @ sol)
    assert all(sum(a*b for a,b in zip(row,sol))==t for row,t in zip(eq,rhs))
    print("integer feasible h1 and singleton sum",h1,3*h1/64,"winning threshold h1 >= 57")
    print("negative counts",[(p,num,M[i]) for i,(p,num) in enumerate(zip(lo,sol)) if num])
    print("low Fourier numerators", list(zip(small,sol[L:])))
```
