```python
from fractions import Fraction as R
from functools import cache
from itertools import product
import sympy as sp

# Eliminate the full core from tI-D. On the last level the proposed
# Schur complement is tI + sum_j q[j] J[j] - gamma J, where J[j]
# indicates a shared prefix of length j. Only gamma uses the radial mode.
def coefficients(b, H, t):
    z = [R(2)]
    for _ in range(1, H):
        z.append(2 + b*t*z[-1]/(t+z[-1]))
    return [None] + [(z[H-j] - (z[H-j-1] if j < H else 0)) / b**(H-j)
                     for j in range(1, H+1)]

def capacity_function(b, H, t):
    q = coefficients(b, H, t)
    assert all(x > 0 for x in q[1:])
    @cache
    def branch(j, k):
        if not k:
            return R(0)
        if j == H:
            assert k == 1
            return 1/(t+q[j])
        m = b**(H-j-1)
        full, rem = divmod(k, m)
        s = full*branch(j+1, m) + branch(j+1, rem)
        return s/(1+q[j]*s)
    return lambda occ: sum(branch(1, k) for k in occ)

b, H, t = 2, 3, R(48)
levels = [[()]]
for j in range(H):
    levels.append([v+(i,) for v in levels[-1] for i in range(b+1 if j == 0 else b)])
core, leaves = sum(levels[:-1], []), levels[-1]
def distance(v, w):
    l = next((i for i,(a,c) in enumerate(zip(v,w)) if a != c), min(len(v),len(w)))
    return len(v)+len(w)-2*l
def D(V,W):
    return sp.Matrix([[distance(v,w) for w in W] for v in V])

A = 48*sp.eye(len(core)) - D(core,core)
assert max(map(sum, D(core,core).tolist())) < 48
X = D(core,leaves)
S = 48*sp.eye(len(leaves)) - D(leaves,leaves) - X.T*A.inv()*X
q = coefficients(b,H,t)
K = 48*sp.eye(len(leaves))
for j in range(1,H+1):
    K += sp.Rational(q[j])*sp.Matrix([[int(v[:j] == w[:j]) for w in leaves] for v in leaves])
gamma = (K-S)[0,0]
assert K-S == gamma*sp.ones(len(leaves))
print("seed t=48; q =", q[1:], "gamma =", gamma)
cap = capacity_function(b,H,t)
for occ in ((4,1,0),(3,2,0)):
    ids = [i for i,v in enumerate(leaves) if i % 4 < occ[v[0]]]
    U = K.extract(ids,ids)
    c = sp.Rational(cap(occ))
    assert sum(U.inv()) == c
    residual = 1-gamma*c
    assert S.extract(ids,ids).det() == U.det()*residual
    print(occ, "capacity =", c, "1-gamma*capacity =", residual)

# Stress the near-full, two-vacancy transfer at much larger sizes.
# The capacity difference has the same desired sign at every positive t
# if concentration minimizes capacity. These checks use rational arithmetic.
for b,h in [(2,8),(2,20),(3,8),(10,5),(100,3)]:
    B = b**h
    n = 1+(b+1)*(B-1)//(b-1)+(b+1)*B-2
    t = R(2*(h+1)*n)
    cap = capacity_function(b,h+1,t)
    C = (B,)*b+(B-2,)
    T = (B,)*(b-1)+(B-1,B-1)
    gap = cap(T)-cap(C)
    assert gap > 0
    e = 0
    while gap < R(1,10**e):
        e += 1
    print("b,h,n =", b,h,n, "capacity gap at t =", t,
          "in [10^-%d,10^-%d)" % (e,e-1))
```
