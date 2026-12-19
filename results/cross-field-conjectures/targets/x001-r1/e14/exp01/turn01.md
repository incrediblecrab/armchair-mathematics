```python
import itertools as it
from fractions import Fraction
from math import lcm
import numpy as np
import sympy as sp
from scipy.optimize import linprog

# Rows and columns are ordered (0,0),(0,1),(0,2),(1,0),(1,1),(1,2).
# The LP variables are the unsigned probabilities, in 6x6 row-major order.
I = np.arange(36).reshape(6, 6)
J = np.ones((6, 6), dtype=int)
J[3:, 3:] = -1
signs = np.array([(1,) + v for v in it.product((-1, 1), repeat=5)])
T = (signs[:, None, :, None] * signs[None, :, None, :]).reshape(-1, 36)
A = T * J.ravel()
A = np.vstack((A, -A))
E = []
for a, b in it.product(range(2), repeat=2):
    E.append(((I // 18 == a) & ((I % 6) // 3 == b)).astype(int).ravel())
E = np.array(E)
# No-signalling follows by flipping a subset of a free triple at a tight
# collapsed CHSH assignment. Include these equalities to speed up discovery.
F = []
for a, i in it.product(range(2), range(3)):
    z = np.zeros((6, 6), int)
    z[3*a+i, :3], z[3*a+i, 3:] = 1, -1
    F.extend([z.ravel(), z.T.ravel()])
B = np.vstack((E, F))
b = np.r_[np.ones(4, int), np.zeros(len(F), int)]

perms = list(it.permutations(range(3)))
w = np.array([list(p) + [3+i for i in q] for p in perms for q in perms])
w = np.vstack((w, w[:, [3,4,5,0,1,2]]))
ind = I[w[:,None,:,None], w[None,:,None,:]].reshape(-1,36)
ind = np.vstack((ind, I.T.ravel()[ind]))

def rank_mod(X, p=1009):
    X = np.array(X, dtype=np.int64) % p
    r = 0
    for j in range(X.shape[1]):
        h = np.flatnonzero(X[r:,j])
        if not len(h):
            continue
        i = r + h[0]
        X[[r,i]] = X[[i,r]]
        X[r] = X[r] * pow(int(X[r,j]), -1, p) % p
        X[r+1:] = (X[r+1:] - X[r+1:,j,None] * X[r]) % p
        r += 1
    return r

# Use the oriented ternary cycle inequality only to bias discovery.
# The exact sign tests and ranks below do not use the LP optimum.
c = np.zeros((6,6), int)
for i,j in it.product(range(3), repeat=2):
    c[i,j] = (j-i)%3                  # A0 -> B0
    c[3+i,j] = (i-j)%3                # B0 -> A1
    c[3+i,3+j] = (j-i-1)%3            # A1 -> B1
    c[i,3+j] = (i-j)%3                # B1 -> A0
rng = np.random.default_rng(7425)
seen = set()
for trial in range(1800):
    noise = rng.choice([.03,.25,.55,1.])
    obj = c.ravel() + noise*rng.normal(size=36)
    sol = linprog(obj, A_ub=A, b_ub=np.full(len(A),2),
                  A_eq=B, b_eq=b, bounds=(0,None), method='highs-ds')
    if not sol.success:
        raise RuntimeError(sol.message)
    f = [Fraction(float(x)).limit_denominator(600) for x in sol.x]
    d = lcm(*(x.denominator for x in f))
    h = np.array([int(x*d) for x in f])
    if np.count_nonzero(h) == 4 or (d,h.tobytes()) in seen:
        continue
    assert min(h)>=0 and np.array_equal(B@h,d*b) and max(A@h)==2*d
    orbit = {row.tobytes() for row in h[ind]}
    seen.update((d,key) for key in orbit)
    N = (h.reshape(6,6)*J)
    V = signs @ N @ signs.T
    mask = abs(V)==2*d
    R = T[mask.ravel()]
    vrank = rank_mod(np.vstack((B,A[A@h==2*d],np.eye(36,dtype=int)[h==0])))
    assert vrank == 36
    r = rank_mod(R)
    if r != 36:
        r = sp.Matrix(R).rank()
    print("trial",trial,"orbit",len(orbit),"M numerator",N.tolist(),
          "denominator",2*d,"abs-tight pairs / 1024",int(mask.sum()),
          "tight tensor rank (1,1)",r,flush=True)
    if len(seen)==5184+1728+432:
        break
print("total distinct nonjoint-orbit images recovered:",len(seen))
```
