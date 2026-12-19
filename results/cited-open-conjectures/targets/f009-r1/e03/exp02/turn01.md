```python
from itertools import combinations, product
from math import gcd, lcm
from fractions import Fraction
import numpy as np
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form

def act(v, j):
    return tuple(v[i ^ j] for i in range(4)) + tuple(v[4 + (i ^ (j >> 1))] for i in range(2))

B = sorted({act(tuple((k >> i) & 1 for i in range(6)), j)
            for k in (0, 3, 5, 15, 22, 48) for j in range(4)})
c = (0, 0, 0, 0, 2, 2)
w = (1, -1, 1, -1, 0, 0)
H = hermite_normal_form(sp.Matrix(B).T)
index = abs(int(H.det()))
adj = np.array(H.adjugate(), dtype=np.int64)
assert index == 4 and not np.any((adj @ np.array([c, w]).T) % index)

# (u,q) coordinates: kernel of u is Z*w and q(w)=1.
def coords(v):
    a, b, d, e, f, k = v
    return (a+b, d-a, e+a, f, k, a)

V = [coords(v) for v in B]
uc = np.array(coords(c)[:-1], dtype=np.int64)

def facets(points):
    pts = sorted(set(map(tuple, points)))
    d = len(pts[0])
    rows = [p + (1,) for p in pts]
    mat = np.array(rows, dtype=np.int64)
    found = set()
    for I in combinations(range(len(pts)), d):
        ns = sp.Matrix([rows[i] for i in I]).nullspace()
        if len(ns) != 1:
            continue
        r = ns[0]
        den = lcm(*(int(x.q) for x in r))
        a = np.array([int(x*den) for x in r], dtype=np.int64)
        a //= gcd(*map(int, a))
        vals = mat @ a
        if vals.min() >= 0:
            a = -a
        elif vals.max() > 0:
            continue
        found.add(tuple(map(int, a)))
    return np.array(sorted(found), dtype=np.int64)  # a*x + last <= 0

FB = facets(V)
FP = facets([v[:-1] for v in V])
# Exact benchmark face check, including B itself.
perms = [[B.index(act(v, j)) for v in B] for j in range(4)]
full = frozenset(range(len(B)))
faces = {full}
for vals in (np.array(V) @ FB[:, :-1].T + FB[:, -1]).T:
    facet = frozenset(np.flatnonzero(vals == 0))
    faces |= {f & facet for f in faces}
big = [f for f in faces if len(f) >= 3]  # all binary generators are extreme
for f in big:
    stab = [p for p in perms if frozenset(p[i] for i in f) == f]
    assert any(all(p[i] == i for p in stab) for i in f)
print("B words, lattice index, faces of dimension >1 with fixed vertex:",
      [sum(x << i for i, x in enumerate(v)) for v in B], index, len(big), flush=True)

A, b, d = FB[:, :5], FB[:, 5], -FB[:, 6]
Ap, dp = FP[:, :5], -FP[:, 5]
k, kp = d - A @ uc, dp - Ap @ uc
# At fixed u and tip mass s: b*q <= d*m-A*u-k*s.
# Thus upper/lower q envelopes are Lipschitz with constant max |k/b|.
N = max((abs(int(ki))+abs(int(bi))-1)//abs(int(bi))
        for ki, bi in zip(k, b) if bi)
T = lcm(1, *(int(x) for x in kp if x > 0))
J = lcm(*(abs(int(x)) for x in b if x))
W = T*J
print("tail begins at N; certified period T; fiber scale W:", N, T, W, flush=True)

# For n<N use direct full-hull facets. Include n=N as an independent
# integer-point check of the first parameter covered by the tail formula.
direct = [facets(V + [tuple(uc)+(n,), tuple(uc)+(-n,)]) for n in range(N+1)]
num = N+T
F = np.zeros((7, 4, num), dtype=np.int64)
F[0] = 1
delta = np.zeros((7, 4), dtype=np.int64)  # change under n -> n+T on the tail
projected = np.array([v[:-1] for v in V]+[tuple(uc)])
lo, hi = projected.min(axis=0), projected.max(axis=0)

for m in range(1, 7):
    ranges = [range(int(m*l), int(m*h)+1) for l, h in zip(lo, hi)]
    rest = np.array(list(product(*ranges[1:])), dtype=np.int64)
    for first in ranges[0]:
        U = np.column_stack((np.full(len(rest), first), rest))
        # The q=0 lift is (0,u0,u1,u2,u3,u4); every other integral
        # lift differs by an integral multiple of w in M.
        U = U[np.all((U @ adj[:, 1:].T) % index == 0, axis=1)]
        R = m*dp - U @ Ap.T
        S = np.full(len(U), m*T, dtype=np.int64)
        for i in np.flatnonzero(kp > 0):
            S = np.minimum(S, R[:, i]*(T//int(kp[i])))
        keep = (S >= 0) & np.all(S[:, None]*kp <= R*T, axis=1)
        U, S = U[keep], S[keep]  # S/T is the exact maximum feasible tip mass
        if not len(S):
            continue
        u0, u1, u2, u3, u4 = U.T
        fixed_g = (u1 == 0) & (u2 == u0) & (u3 == u4)
        # h and gh reverse w. Their unique real fixed lifts have
        # q=u0/2 and q=u2/2 respectively, and belong to the hull by averaging.
        F[m, 1] += np.count_nonzero((u2-u1 == u0) & (u0 % 2 == 0))
        F[m, 3] += np.count_nonzero((u0-u1 == u2) & (u3 == u4) & (u2 % 2 == 0))
        delta[m, 0] += 2*S.sum()
        delta[m, 2] += 2*S[fixed_g].sum()

        R = (m*d-U @ A.T)*T-S[:, None]*k
        pos, neg = b > 0, b < 0
        upper = (R[:, pos]*(J//b[pos])).min(axis=1)
        lower = (R[:, neg]*(J//b[neg])).max(axis=1)
        assert np.all(lower <= upper)
        for n in range(N, num):
            tall = n*S*J
            count = (upper+tall)//W + (tall-lower)//W + 1
            F[m, 0, n] += count.sum()
            F[m, 2, n] += count[fixed_g].sum()
            if n == N:
                at_N = count

        for n, fac in enumerate(direct):
            fb = fac[:, 5]
            rhs = -m*fac[:, 6] - U @ fac[:, :5].T
            upper0 = (rhs[:, fb > 0]//fb[fb > 0]).min(axis=1)
            minus_lower0 = (rhs[:, fb < 0]//(-fb[fb < 0])).min(axis=1)
            count = upper0 + minus_lower0 + 1
            assert np.all(count >= 0)
            if n == N:
                assert np.array_equal(count, at_N)
            else:
                F[m, 0, n] += count.sum()
                F[m, 2, n] += count[fixed_g].sum()
    print("m", m, "count slopes (1,g)",
          [str(Fraction(int(delta[m,j]),T)) for j in (0,2)],
          "constant counts (h,gh)", F[m,[1,3],0].tolist(), flush=True)

def numerator(counts):
    out = np.zeros_like(counts)
    for j, dim in enumerate((6,4,3,3)):
        den = np.array([1], dtype=np.int64)
        for s in [-1]*(dim+1)+[1]*(6-dim):
            den = np.convolve(den, [1,s])
        for a in range(7):
            out[a:,j] += den[a]*counts[:7-a,j]
    return out

tr, step = numerator(F), numerator(delta)
fourier = np.array([[1, (-1)**h, (-1)**g, (-1)**(g+h)]
                    for g,h in product(range(2),repeat=2)], dtype=np.int64)
mult4 = np.einsum("ij,djn->din", fourier, tr)
step4 = step @ fourier.T
assert not np.any(mult4 % 4) and not np.any(step4 % 4)
mult, inc = mult4//4, step4//4
print("degree 3 trace slopes:", [str(Fraction(int(i),T)) for i in step[3]])
print("degree 3: n; fixed counts by group element for m=1,2,3; traces; multiplicities")
for n in range(min(num,20)):
    print(n, F[1:4,:,n].T.tolist(), tr[3,:,n].tolist(), mult[3,:,n].tolist())
print("multiplicity increments per tail period, by degree:", inc.tolist())
print("minimum multiplicity by degree over initial parameters and one tail period:",
      mult.min(axis=(1,2)).tolist())
for i, a, n in np.argwhere(mult < 0)[:5]:
    print("NEGATIVE", int(n), int(i), int(a), int(mult[i,a,n]))
for i, a in np.argwhere(inc < 0)[:5]:
    t = max(0, int(mult[i,a,N])//int(-inc[i,a])+1)
    print("NEGATIVE TAIL", N+t*T, int(i), int(a), int(mult[i,a,N]+t*inc[i,a]))
```
