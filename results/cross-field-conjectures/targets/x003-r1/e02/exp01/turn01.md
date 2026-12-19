```python
import os
for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[var] = "1"

import time
import warnings
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd

import numpy as np
from scipy.optimize import minimize

def labels(r):
    return [m for m in product(range(-r, r+1), repeat=3)
            if m > (0, 0, 0) and gcd(*m) == 1]

L = labels(2)
assert len(L) == 49
M = np.array(L, dtype=float)
I = np.eye(3)
rng = np.random.default_rng(20261204)
grad = np.r_[np.zeros(18), -1.]
bounds = [(-.8, .8)]*9 + [(-8/3, 8/3)]*9 + [(-3., .06)]

def unpack(x):
    return x[:9].reshape(3, 3), x[9:18].reshape(3, 3), x[18]

def eq(x):
    B, Y, t = unpack(x)
    return (B.T @ Y - I).ravel()

def eqjac(x):
    B, Y, t = unpack(x)
    J = np.zeros((9, 19))
    J[:, :9] = np.einsum("il,kj->ijkl", I, Y).reshape(9, 9)
    J[:, 9:18] = np.einsum("ki,jl->ijkl", B, I).reshape(9, 9)
    return J

def ine(x):
    B, Y, t = unpack(x)
    return np.r_[abs(M @ B.T).sum(1)-1-t, abs(M @ Y.T).sum(1)-3-t]

def inejac(x):
    B, Y, t = unpack(x)
    J = np.zeros((98, 19))
    for k, A in enumerate((B, Y)):
        J[49*k:49*(k+1), 9*k:9*(k+1)] = (
            np.sign(M @ A.T)[:, :, None] * M[:, None, :]).reshape(49, 9)
    J[:, -1] = -1
    return J

constraints = (dict(type="eq", fun=eq, jac=eqjac),
               dict(type="ineq", fun=ine, jac=inejac))

def start(i):
    if i == 0:
        return np.array([[3,-2,1], [-2,1,3], [1,3,-2]], dtype=float)/6
    while True:
        if i % 2:
            B = rng.uniform(-.8, .8, (3, 3))
        else:
            U, R = np.linalg.qr(rng.normal(size=(3, 3)))
            U = U * np.sign(np.diag(R))
            H = np.diag(rng.uniform(.46, .74, 3))
            H[0,1], H[0,2], H[1,2] = rng.uniform(-.5, .5, 3)*H.diagonal()[[0,0,1]]
            B = U @ H
        if not .14 < abs(np.linalg.det(B)) < .26:
            continue
        Y = np.linalg.inv(B).T
        lo, hi = abs(Y).max()*3/8, .8/abs(B).max()
        if lo > hi:
            continue
        p = abs(M @ B.T).sum(1).min()
        q = abs(M @ Y.T).sum(1).min()
        scale = np.clip(q/(1+np.sqrt(1+p*q)), lo, hi)
        return B*scale

def cross(x, y):
    return [x[1]*y[2]-x[2]*y[1], x[2]*y[0]-x[0]*y[2], x[0]*y[1]-x[1]*y[0]]

def exact_min(A, labs):
    return min((sum(abs(a*x+b*y+c*z) for a,b,c in A), (x,y,z))
               for x,y,z in labs)

best_margin = None
best_product = None
equality_reps = {}
EL = np.array(L, dtype=object)

def certify(B, s):
    global best_margin, best_product
    A = [[int(round(v*s)) for v in row] for row in B]
    C = [cross(A[(i+1)%3], A[(i+2)%3]) for i in range(3)]
    d = sum(x*y for x,y in zip(A[0], C[0]))
    if not d:
        return
    D = abs(d)
    if d < 0:
        C = [[-v for v in row] for row in C]
    a = max(abs(v) for row in A for v in row)
    c = max(abs(v) for row in C for v in row)
    pa = abs(EL @ np.array(A, dtype=object).T).sum(1)
    qa = abs(EL @ np.array(C, dtype=object).T).sum(1)
    P, Q = int(min(pa)), int(min(qa))
    # Bound every label that could match or improve either witness.
    rP, rQ = P*c//D, Q*a//D
    if rP > 2:
        P, _ = exact_min(A, labels(rP))
    if rQ > 2:
        Q, _ = exact_min(C, labels(rQ))
    val = F(P*Q, D)
    if val > 3:
        print("EXACT VIOLATION: integer column basis A (printed by rows)", A,
              "D", D, "D*A^-T", C, "P,Q", (P,Q),
              "exhaustive label radii", (rP,rQ), "product", val)
        lo, hi = max(F(5*a,4), F(3*D,Q)), min(F(8*D,3*c), F(P))
        if lo < hi:
            z = (lo+hi)/2
            print("normalized B=A/z, z =", z, "exact common margin",
                  min(P/z-1, z*Q/D-3))
        raise SystemExit
    if 5*a > 4*s or 3*s*c > 8*D:
        return
    t = min(F(P,s)-1, F(s*Q,D)-3)
    rec = (A, s, D, P, Q)
    if best_margin is None or t > best_margin[0]:
        best_margin = (t, rec)
    if best_product is None or val > best_product[0]:
        best_product = (val, rec)
    if t == 0 and val == 3:
        key = (int(sum(pa == P)), int(sum(qa == Q)))
        if key not in equality_reps or s < equality_reps[key][1]:
            equality_reps[key] = rec

deadline = time.monotonic() + 210
margins, statuses, patterns, centers = [], Counter(), Counter(), {}
warnings.filterwarnings("ignore", message="Values in x were outside bounds")
certify(start(0), 6)

for i in range(1001):
    if time.monotonic() > deadline:
        break
    B = start(i)
    Y = np.linalg.inv(B).T
    t0 = min(abs(M @ B.T).sum(1).min()-1, abs(M @ Y.T).sum(1).min()-3)
    x0 = np.r_[B.ravel(), Y.ravel(), t0]
    res = minimize(lambda x: -x[-1], x0, jac=lambda x: grad, method="SLSQP",
                   bounds=bounds, constraints=constraints,
                   options=dict(maxiter=120, ftol=2e-12))
    statuses[int(res.status)] += 1
    B = res.x[:9].reshape(3,3)
    if abs(np.linalg.det(B)) < .02:
        continue
    Y = np.linalg.inv(B).T
    p, q = abs(M @ B.T).sum(1), abs(M @ Y.T).sum(1)
    t = min(p.min()-1, q.min()-3)
    if abs(Y).max() > 8/3+1e-7:
        continue
    if i:
        margins.append(t)
    if i and abs(t) < 1e-8:
        key = (int(sum(p < p.min()+1e-7)), int(sum(q < q.min()+1e-7)))
        patterns[key] += 1
        centers.setdefault(key, np.round(B, 11).tolist())
    scales = [10**6, 10**11]
    if abs(t) < 1e-8:
        scales += [6, 12, 18, 24, 30, 36, 42, 48, 60]
    if t > 0 or p.min()*q.min() > 3:
        scales += [10**13, 10**15]
    for s in scales:
        certify(B, s)

print("solver statuses (0=success)", dict(statuses))
if margins:
    print("independent endpoints", len(margins), "numerical common-margin quantiles",
          np.quantile(margins, [0,.5,.9,.99,1]).tolist(),
          "within 1e-8 of zero", sum(abs(t)<1e-8 for t in margins))
print("exact best common margin and (A,s,D,P,Q)", best_margin)
print("exact best product and (A,s,D,P,Q)", best_product)
print("exact normalized equality representatives by contact counts", equality_reps)
print("numerical near-zero contact patterns", patterns.most_common())
for k, n in patterns.most_common(6):
    print("center for interval subdivision", k, centers[k])
```
