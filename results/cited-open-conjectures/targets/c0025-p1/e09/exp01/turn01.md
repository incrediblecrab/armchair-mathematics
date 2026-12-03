```python
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from math import gcd, prod
import numpy as np
import sympy as sp

q = 3
bound = Q(89, 325)
I = np.eye(4, dtype=np.int64)
# Rows are the simple roots evaluated on the simple coroots.
A = np.array([[2,-1,0,0], [-1,2,-2,0], [0,-1,2,-1], [0,0,-1,2]], dtype=np.int64)
gens = [I - np.outer(I[i], A[i]) for i in range(4)]
W = [I]
seen = {I.tobytes()}
for w in W:
    for r in gens:
        v = r @ w
        if v.tobytes() not in seen:
            seen.add(v.tobytes())
            W.append(v)
W = np.stack(W)
assert len(W) == 1152
roots = np.unique(np.vstack([A @ w for w in W]), axis=0)
assert len(roots) == 48

# The three toral involutions with B4 centralizer form one Weyl orbit.
for z in product(range(2), repeat=4):
    T2 = np.unique((W @ np.array(z)) % 2, axis=0)
    if len(T2) == 3:
        break
assert len(T2) == 3
assert all(np.count_nonzero((roots @ t) % 2 == 0) == 32 for t in T2)

weyl_classes = []
unused = {w.tobytes() for w in W}
for w in W:
    if w.tobytes() not in unused:
        continue
    orbit = [w]
    unused.remove(w.tobytes())
    for v in orbit:
        for r in gens:
            u = r @ v @ r
            if u.tobytes() in unused:
                unused.remove(u.tobytes())
                orbit.append(u)
    weyl_classes.append((w, len(orbit)))
assert len(weyl_classes) == 25 and not unused

mass = defaultdict(Q)
meets_H = set()
central_involution = {}
info = {}
for w, mult in weyl_classes:
    M = sp.Matrix((q*w - I).tolist())
    D = abs(int(M.det()))
    cols = np.array(M.adjugate().tolist(), dtype=np.int64).T
    # T_w = (qw-I)^(-1) Z^4 / Z^4, with coordinates stored modulo D.
    zero = (0,0,0,0)
    points = [zero]
    seen = {zero}
    for v in points:
        for col in cols:
            u = tuple(map(int, (v + col) % D))
            if u not in seen:
                seen.add(u)
                points.append(u)
    assert len(points) == D
    fixed_t = T2[np.all((T2 @ w.T) % 2 == T2, axis=1)]
    for v in points:
        h = gcd(D, *v)
        d = D // h
        x = np.array(v, dtype=np.int64) // h
        images = (W @ x) % d
        k = (d, int((images @ np.array([d**3, d*d, d, 1])).min()))
        # Rational-torus averaging gives the entire Jordan-decomposition
        # stratum, not just its semisimple elements.
        mass[k] += Q(mult, len(W)*D)
        if len(fixed_t):
            meets_H.add(k)
        R = roots[(roots @ x) % d == 0]
        central = any(np.all((R @ t) % 2 == 0) for t in fixed_t)
        assert central_involution.setdefault(k, central) == central
        info.setdefault(k, (w, R))

assert len(mass) == 81 and sum(mass.values()) == 1
orderG = q**24 * prod(q**i-1 for i in (2,6,8,12))
orderH = q**16 * prod(q**i-1 for i in (2,4,6,8))
print("group order, action degree:", orderG, orderG//orderH)
print("semisimple classes, unrestricted weight:", len(mass), sum(mass.values()))

missing = mass.keys() - meets_H
rows = Counter()
for k, weight in mass.items():
    N = len(info[k][1])//2
    c = Q(q**(2*N), 1) / weight
    assert c.denominator == 1 and orderG % int(c) == 0
    assert int(c) % q**N == 0 and (int(c)//q**N) % 3 != 0
    if k in missing:
        rows[(k[0], q**N, int(c))] += 1
print("missing rows (order of s, |C|_3, |C|, multiplicity):")
for row, n in sorted(rows.items()):
    print(*row, n)
lower = sum((mass[k] for k in missing), Q(0))
print("missing semisimple strata, subtotal, margin:", len(missing), lower, lower-bound)

if lower < bound:
    # A regular unipotent in C has no commuting semisimple elements
    # outside Z(C). Counting regular unipotents via their unique Borel
    # gives total class weight 1/(q^rank(C_der) * |Z(C)^0(F_q)|).
    extra = Counter()
    for k in meets_H:
        if central_involution[k]:
            continue
        w, R = info[k]
        B = sp.Matrix.hstack(*sp.Matrix(R.tolist()).nullspace()) if len(R) and len(R) < 48 and sp.Matrix(R.tolist()).rank() < 4 else None
        if not len(R):
            B = sp.eye(4)
        if B is None:
            dim, zorder = 0, 1
        else:
            dim = B.cols
            piv = list(B.T.rref()[1])
            MB = sp.Matrix((q*w-I).tolist()) * B
            det = abs(MB.extract(piv, range(dim)).det() / B.extract(piv, range(dim)).det())
            assert det.is_Integer
            zorder = int(det)
        den = q**(4-dim) * zorder
        assert Q(1, den) <= mass[k]
        extra[(k[0], den)] += 1
    print("additional regular rows (order of s, weight denominator, multiplicity):")
    for row, n in sorted(extra.items()):
        print(*row, n)
    lower += sum(Q(n, den) for (_, den), n in extra.items())
    print("augmented subtotal, margin:", lower, lower-bound)

print("action excluded:", lower >= bound)
```
