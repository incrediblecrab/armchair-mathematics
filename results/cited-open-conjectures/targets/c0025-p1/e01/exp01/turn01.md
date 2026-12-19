```python
from collections import Counter
from fractions import Fraction
from itertools import product
from math import lcm, prod

import numpy as np
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_form

I = np.eye(4, dtype=np.int64)
cartan = np.array([[2,-1,0,0], [-1,2,-1,0], [0,-2,2,-1], [0,0,-1,2]])
S = []
for i in range(4):
    s = I.copy()
    s[:, i] -= cartan[i]
    S.append(s)
F0 = np.diag([2,2,1,1]) @ I[::-1]
assert np.array_equal(F0 @ F0, 2*I)
assert all(np.array_equal(F0 @ S[i], S[3-i] @ F0) for i in range(4))

W = {I.tobytes(): I}
queue = [I]
for w in queue:
    for s in S:
        v = s @ w
        if v.tobytes() not in W:
            W[v.tobytes()] = v
            queue.append(v)
assert len(W) == 1152

J = (I, S[0], S[3], S[0] @ S[3])
levi = {(a @ F0).tobytes() for a in J}
twists = {(w @ F0).tobytes(): w @ F0 for w in W.values()}
remaining = set(twists)
classes, marked_twists = [], []
while remaining:
    seed = min(remaining)
    orbit = {seed}
    queue = [twists[seed]]
    for M in queue:
        for s in S:
            N = s @ M @ s
            key = N.tobytes()
            if key not in orbit:
                orbit.add(key)
                queue.append(N)
    remaining -= orbit
    covered = bool(orbit & levi)
    classes.append((twists[seed], len(orbit), covered))
    if covered:
        marked_twists.extend(queue)
assert len(classes) == 11 and sum(c for _, c, _ in classes) == 1152

def torus(M, k):
    A = sp.Matrix((k*M-I).tolist())
    smith = [abs(int(s)) for s in smith_normal_form(A, domain=sp.ZZ).diagonal()]
    d = lcm(*smith)
    # x = A^-1 b modulo Z^4; column Hermite form gives b modulo A Z^4.
    H = hermite_normal_form(A)
    B = d*A.inv()
    assert all(v.is_Integer for v in B)
    reps = np.array(list(product(*(range(int(h)) for h in H.diagonal()))),
                    dtype=np.int64)
    X = reps @ np.array(B.tolist(), dtype=np.int64).T % d
    assert len(X) == prod(smith) == len(np.unique(X, axis=0))
    assert not np.any(X @ (k*M-I).T % d)
    return d, X

t = sp.symbols("t")
for m in (1, 2, 3):
    k, q = 2**m, 2**(2*m+1)
    levi_tori = [torus(a @ F0, k) for a in J]
    L = lcm(*(d for d, _ in levi_tori))
    assert L == q*q-1
    if q == 8:
        # Independent check: explicitly saturate the four Levi tori under W.
        U = set()
        for d, X in levi_tori:
            Y = X * (L//d)
            for w in W.values():
                U.update(row.tobytes() for row in (Y @ w.T % L))
        print("q=8 explicit |U|:", len(U))

    fixed = Fraction()
    rows = []
    for M, c, covered in classes:
        d, X = torus(M, k)
        n = len(X)
        # U has exponent dividing L. Express eligible points with denominator L.
        Z = X*L
        Y = Z[np.all(Z % d == 0, axis=1)] // d
        if covered:
            assert len(Y) == n
            h = n
        else:
            hit = np.zeros(len(Y), dtype=bool)
            for N in marked_twists:
                hit |= np.all(Y @ (k*N-I).T % L == 0, axis=1)
            h = int(hit.sum())
        if q == 8:
            assert h == sum(row.tobytes() in U for row in Y)
            polynomial = sp.factor((t*sp.Matrix(M.tolist())-sp.eye(4)).det())
            if polynomial.subs(t, k) < 0:
                polynomial = -polynomial
            rows.append((n, h, c, str(polynomial)))
        fixed += Fraction(c*h, 1152*n)

    delta = 1-fixed
    A, B = delta.as_integer_ratio()
    order = q**12 * (q**6+1) * (q**4-1) * (q**3+1) * (q-1)
    degree = (q**6+1) * (q**2+1) * (q**3+1)
    assert order % B == 0
    if rows:
        print("(|K_w|, |K_w intersect U|, Weyl multiplicity, order at k=2^m)")
        for row in sorted(rows):
            print(row)
    print("q =", q, "degree =", degree, "|G| =", order,
          "derangements =", (order//B)*A, "delta =", delta,
          "325A-89B =", 325*A-89*B, flush=True)
```
