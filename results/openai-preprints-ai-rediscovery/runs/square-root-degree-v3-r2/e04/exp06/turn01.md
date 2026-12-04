```python
from itertools import product
from math import comb, isqrt
import numpy as np
from scipy.optimize import linprog

sizes = (1, 1, 2, 3, 3)
w = (6, 5, 3, 3, 4)
cells = list(product(*(range(n + 1) for n in sizes)))
X = [x for x in cells if x[0] == 0]
rows = [k for k in cells if sum(k) % 2 == 1]

def K(n, k, h):
    return sum((-1)**i * comb(h,i) * comb(n-h,k-i)
               for i in range(k+1) if i <= h and k-i <= n-h)

from math import prod
M = np.array([2*prod(comb(n,h) for n,h in zip(sizes,x)) for x in X], dtype=np.int64)
L = np.array([sum(v*(n-2*h) for v,n,h in zip(w,sizes,x)) for x in X], dtype=np.int64)
c = M*L
A = np.array([[int(m)*prod(K(n,j,h) for n,j,h in zip(sizes,k,x))
               for m,x in zip(M,X)] for k in rows], dtype=np.int64)
cost = np.array([sum(v*v*j for v,j in zip(w,k)) for k in rows])
assert len(X) == len(rows) == 96 and M.sum() == 1024
assert np.array_equal(A.T @ np.array([v if sum(k)==1 else 0
    for k in rows for v in [sum(a*b for a,b in zip(w,k))]]), c)

# Any integer y gives the rigorous upper bound ||Q*c - A_forbidden.T*y||_1 / Q.
hard = []
Q = 10**8
caps = sorted(set(map(int,cost)) | {0})
for D in caps:
    forbidden = A[cost>D]
    res = linprog(-c, A_eq=forbidden if len(forbidden) else None,
                  b_eq=np.zeros(len(forbidden)) if len(forbidden) else None,
                  bounds=(-1,1), method="highs")
    assert res.success
    y = np.rint(-Q*res.eqlin.marginals).astype(np.int64)
    U = sum(map(abs, map(int, Q*c - forbidden.T@y)))
    # c*g for a sign vector lies in c.sum() + 2*gcd(c) Z.
    step = 2*int(np.gcd.reduce(abs(c)))
    B = int(c.sum()) + step*((U//Q-int(c.sum()))//step)
    if B > isqrt(1024**2*D):
        hard.append(D)
        print(f"D={D:3d}  LP={-res.fun:9.3f}  lattice_upper={B:5d}  target>{isqrt(1024**2*D)}")
print("caps",len(caps),"certified",len(caps)-len(hard),"remaining",hard)
```
