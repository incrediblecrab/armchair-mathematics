```python
from math import comb
from itertools import product
from functools import lru_cache
from collections import Counter
import numpy as np
from scipy.optimize import linprog
import sympy as sp

# Pad to 32 bits: each relevant bit has influence >= 2^-3
# (its nonzero derivative has degree <= 3), and total influence is <= 4.
n = 32
def B(i,j):
    return comb(i,j) if 0 <= j <= i else 0
W = np.array([[B(n-j,k-j) for j in range(5)] for k in range(n+1)],dtype=np.int64)
caps = W[:,0]
rows = []
for a,b,k,l in product(range(2), range(2), range(n+1), range(n+1)):
    s,t = (1-2*a)*k,(2*b-1)*l
    for v in range(17): # 16 Q(1/2) is an integer from 0 to 16
        d = v-8*(a+b)-2*(s-t)
        if d:
            rows.append((a,s,3*(b-a)-2*s-t+d,-2*(b-a)+s+t-2*d,d))
C = np.array(rows,dtype=np.int64)
A = C @ W.T
C = C[((A>=0)&(A<=caps)).all(axis=1)]
print("32-bit quartic layer profiles",len(C),flush=True)

# Exact interior fixed-point test using sign-invariant intervals.
x = sp.symbols("x")
X = sp.Poly(x,x)
def hit(c):
    Q = sp.Poly.from_list(c[::-1],x,domain=sp.ZZ)
    D = Q.diff()
    roots = sp.polys.polytools.intervals([Q-X,D-2,D+2],inf=0,sup=1)
    return any(0 in ids and 1 not in ids and 2 not in ids
               and not (a==b and b in (0,1))
               and abs(D.eval((a+b)/2))>2 for (a,b),ids in roots)
hits = [c for row in C if hit(c:=tuple(map(int,row)))]
print("fixed-point hits",len(hits),flush=True)

# Feasibility after symmetrization over sensitive vs insensitive bits
# at an endpoint, including both the value and the slopes there.
@lru_cache(None)
def system(k):
    m = n-k
    uv = [(u,h-u) for h in range(2,5) for u in range(h+1) if u<=k and h-u<=m]
    ij = list(product(range(k+1),range(m+1)))
    M = np.array([[B(i,u)*B(j,v)/(B(k,u)*B(m,v)) for u,v in uv] for i,j in ij])
    H = np.array([[int(u+v==h) for u,v in uv] for h in range(2,5)])
    return np.vstack([M,-M]),H,np.array([i for i,j in ij])
def status(c):
    a,s,*h = c
    M,H,z = system(abs(s))
    z = a + (1-2*a)*z
    return linprog(np.zeros(H.shape[1]),A_ub=M,b_ub=np.r_[1-z,z],
                   A_eq=H,b_eq=h,bounds=(None,None)).status
def flip(c):
    return tuple((-1)**j*sum(B(i,j)*c[i] for i in range(j,5)) for j in range(5))
counts = Counter()
survive = []
for c in hits:
    pair = (status(c),status(flip(c)))
    counts[pair] += 1
    if pair==(0,0):
        survive.append(c)
print("endpoint LP statuses",counts)
print("surviving profiles",len(survive))
for c in survive[:100]:
    least = next(m for m in range(4,33) if all(0<=sum(B(m-j,k-j)*v for j,v in enumerate(c))<=B(m,k) for k in range(m+1)))
    print(least,c)
```
