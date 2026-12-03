```python
import itertools as it
import numpy as np
from scipy.optimize import linprog

N = 16
cells = [k for k in it.combinations_with_replacement(range(N), 4)
         if N-3 <= sum(k) <= N-1]
idx = {k:i for i,k in enumerate(cells)}
n = len(cells)
old = np.array([1 + (max(k) < N//2) for k in cells])
def add(row, k, v):
    row[idx[tuple(sorted(k))]] += v

# Coordinates here are y_i = N lambda_i. On each open edge-projection
# chamber the fiber integral is affine; retain the interior cell labels
# when taking limits to an integer vertex.
edge = set()
for p in range(N):
    for q in range(p,N):
        for a,b in it.product(range(2),repeat=2):
            T = N-p-q-a-b
            if T <= 0: continue
            row = np.zeros(n,dtype=int)
            for k in range(T):
                add(row,(k,T-1-k,p,q),1)
            edge.add(tuple(row))
E = np.array(sorted(edge))

# For opposite-edge midpoint lines use y=(t,t+N-b-c,b-t,c-t).
# b,c live in [0,N]^2. Breakpoints can exchange order only where
# b, c, b+c, or b-c is integral. All chamber vertices are integer
# pairs or pairs of half-integers. All four y_i vary, so traces are
# continuous there. Double all chord coefficients to keep integers.
mid = {}
for B in range(2*N+1):
    for C in range(B,2*N+1,2):
        X = 2*N-B-C
        lo,hi = max(0,-X),min(B,C)
        if lo >= hi: continue
        row = np.zeros(n,dtype=int)
        for t in range(lo,hi):
            add(row,((2*t+1)//4,(2*t+1+2*X)//4,
                     (2*B-2*t-1)//4,(2*C-2*t-1)//4),1)
        mid.setdefault(tuple(row),(B,C))
M = np.array(list(mid))
rhs = E @ old
print("variables, edge tests, midpoint tests:", n,len(E),len(M))
r = linprog(np.r_[np.zeros(n),1.],
            A_eq=np.c_[E,np.zeros(len(E))],b_eq=rhs,
            A_ub=np.c_[M,-np.ones(len(M))],b_ub=np.zeros(len(M)),
            bounds=(0,None),method="highs-ds")
print(r.message)
if r.success:
    print("old max, optimum max, cap (in doubled grid coordinates):",
          max(M @ old),r.fun,2*N/np.sqrt(2))
    print("nonzero density entries, support of edge and midpoint duals:",
          sum(r.x[:-1]>1e-8),sum(abs(r.eqlin.marginals)>1e-8),
          sum(abs(r.ineqlin.marginals)>1e-8))
    from fractions import Fraction as Q
    print("denominators among densities:",
          sorted({Q(float(x)).limit_denominator(10**7).denominator for x in r.x}))
    print("midpoint dual:",[(mid[row],str(Q(float(w)).limit_denominator(10**6)))
          for row,w in zip(mid,r.ineqlin.marginals) if abs(w)>1e-8])
```
