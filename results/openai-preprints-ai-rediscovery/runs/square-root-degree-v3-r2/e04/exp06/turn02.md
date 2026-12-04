```python
from itertools import product
from math import comb, prod, lcm, gcd
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

# Merge the two weight-3 blocks. Dual certificates on this coarser grid
# apply even to nonsymmetric, non-Boolean functions bounded by 1.
n, w = (1,1,5,3), (6,5,3,4)
cells = list(product(*(range(a+1) for a in n)))
X = [x for x in cells if x[0] == 0]
rows = [k for k in cells if sum(k)%2]
cost = [sum(a*b*b for a,b in zip(k,w)) for k in rows]
caps = sorted(set(cost) | {0})
M = [2*prod(comb(a,h) for a,h in zip(n,x)) for x in X]
L = [sum(b*(a-2*h) for a,b,h in zip(n,w,x)) for x in X]

def K(n,k,h):
    return sum((-1)**i * comb(h,i)*comb(n-h,k-i)
               for i in range(max(0,k-n+h),min(h,k)+1))

V = [[prod(K(a,j,h) for a,j,h in zip(n,k,x)) for x in X] for k in rows]
A = np.array(V)*np.array(M)
c = np.array(M)*np.array(L)
assert len(X)==len(rows)==48 and sum(M)==1024

def cert(D, ids):
    ids = list(ids)
    if ids:
        r = linprog(-c, A_eq=A[ids], b_eq=np.zeros(len(ids)),
                    bounds=(-1,1), method="highs")
        assert r.success
        y = -r.eqlin.marginals
    else:
        y = []
    def test(Q, Y):
        U = sum(m*abs(Q*z-sum(v*V[i][j] for i,v in zip(ids,Y)))
                for j,(m,z) in enumerate(zip(M,L)))
        if U**2 <= D*(1024*Q)**2:
            g = gcd(Q, gcd(*Y)) if Y else Q
            return Q//g, {i:v//g for i,v in zip(ids,Y) if v}, Fraction(U,Q)
    for Q in (1,2,3,4,5,6,8,10,12,16,24,32,60,120,1000,10**6):
        s = test(Q,[round(float(v)*Q) for v in y])
        if s is not None:
            return s
    Y = [Fraction(float(v)).limit_denominator(10**6) for v in y]
    Q = lcm(*(v.denominator for v in Y))
    return test(Q,[int(Q*v) for v in Y])

p = 0
while p < len(caps):
    D = caps[p]
    best = None
    for q in range(p,len(caps)):
        s = cert(D,[i for i,t in enumerate(cost) if t>caps[q]])
        if s is None:
            break
        best = (q,s)
    if best is None:
        print("No bounded-real certificate at",D)
        p += 1
        continue
    q,(Q,B,U) = best
    for i in sorted(B,key=lambda j:abs(B[j])):
        if i not in B:
            continue
        s = cert(D,[j for j in B if j!=i])
        if s is not None:
            Q,B,U = s
    end = caps[q+1]-1 if q+1 < len(caps) else 154
    print(f"D={D}..{end}: Q={Q}, upper numerator={U}, rows=",
          [(rows[i],v) for i,v in B.items()])
    assert all(cost[i]>end for i in B)
    p = q+1
```
