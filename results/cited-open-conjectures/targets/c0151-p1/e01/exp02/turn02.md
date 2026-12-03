```python
from itertools import product, islice
from fractions import Fraction
from math import gcd
import numpy as np
import sympy as sp

x = sp.Symbol("x")
D = 4096

def representatives(k, alphabet):
    for v in product(alphabet, repeat=k):
        if gcd(*v) != 1 or v[0] != min(v):
            continue
        if all(v <= u[i:] + u[:i] for u in (v, v[::-1]) for i in range(k)):
            yield v

def isolate(A, w, periodic):
    Q = sp.Matrix(A.tolist()) * sp.diag(*w)
    p = Q.charpoly(x).as_poly()
    blocks = [(p, 1)]
    if periodic:
        T = Q[:5, :5] + Q[:5, 5:10] + Q[:5, 10:15]
        p0 = T.charpoly(x).as_poly()
        c, factors = p.exquo(p0).sqf_list()
        assert c == 1 and all(e % 2 == 0 for f, e in factors)
        p1 = sp.Poly(1, x)
        for f, e in factors:
            p1 *= f**(e//2)
        assert p0 * p1**2 == p
        blocks = [(p0, 1), (p1, 2)]
    lo = hi = sp.S.Zero
    for f, copies in blocks:
        roots = f.intervals(eps=sp.Rational(1, 10**10))
        assert sum(m for _, m in roots) == f.degree()
        for (a, b), m in roots:
            lo += copies*m*max(0, a)**2
            hi += copies*m*max(0, b)**2
    norm = sp.Rational(9, 4*sum(w)**2)
    return Fraction(lo*norm), Fraction(hi*norm), blocks

def run(h, alphabet, periodic=False):
    k = 4*h-1
    i = np.arange(k)
    dist = (i[:, None] - i) % k
    A = ((dist >= h) & (dist <= k-h)).astype(np.int64)
    rows = representatives(5 if periodic else k, alphabet)
    scores = []
    while batch := list(islice(rows, 128)):
        W = np.array([v*3 if periodic else v for v in batch], dtype=np.int64)
        R = np.sqrt(W)
        eig, U = np.linalg.eigh(R[:, :, None]*A*R[:, None, :])
        Y = np.rint(D*U*np.sqrt(np.maximum(-eig, 0))[:, None, :]/R[:, :, None])
        assert np.isfinite(Y).all() and np.abs(Y).max() < 10**6
        Y = Y.astype(np.int64)
        # On the full graph, repeat row i of Y for every vertex in cell i.
        # -YY^T/D^2 is negative semidefinite, so its squared Frobenius
        # distance from adjacency is an upper bound on s+.
        E = (A*D**2 + Y @ Y.transpose(0, 2, 1)).astype(object)
        num = (E**2 * W[:, :, None] * W[:, None, :]).sum(axis=(1, 2))
        for v, w, z in zip(batch, W, num):
            scores.append((Fraction(9*int(z), 4*int(w.sum())**2*D**4), v))

    scores.sort(reverse=True)
    lo = hi = Fraction(0)
    refined = 0
    for upper, v in scores:
        if upper < lo:
            break
        w = v*3 if periodic else v
        a, b, ps = isolate(A, w, periodic)
        assert a <= upper
        refined += 1
        if a > lo:
            lo, best, bestps = a, v, ps
        hi = max(hi, min(upper, b))
        if a > 1:
            print("COUNTEREXAMPLE:", h, w, "n", sum(w), "ratio in", a, b,
                  "polynomials", ps, flush=True)
            return
    scale = 10**9
    print("h", h, "period", 5 if periodic else k, "alphabet", alphabet,
          "orbits", len(scores), "root-refined", refined,
          "max 9s+/(4n^2) in billionths", (lo*scale).__floor__(), (hi*scale).__ceil__(),
          "witness", best, "polynomial blocks",
          [(sp.factor(f.as_expr()), m) for f, m in bestps], flush=True)

run(2, (1, 2, 4, 8, 16))
run(4, (1, 2, 4, 8, 16, 32), True)
run(3, (1, 4, 16))
run(4, (1, 16))
```
