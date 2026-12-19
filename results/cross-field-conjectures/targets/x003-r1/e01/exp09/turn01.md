```python
from fractions import Fraction
from itertools import product
from math import gcd
import numpy as np

m, height = 24, 18
Z = np.array([z for z in product(range(-4, 5), repeat=3) if z > (0, 0, 0)],
             dtype=np.int64).T
assert Z.shape == (3, 364)

def rotation(q):
    a, x, y, z = q
    return [[a*a+x*x-y*y-z*z, 2*(x*y-a*z), 2*(x*z+a*y)],
            [2*(x*y+a*z), a*a-x*x+y*y-z*z, 2*(y*z-a*x)],
            [2*(x*z-a*y), 2*(y*z+a*x), a*a-x*x-y*y+z*z]]

qs = []
for a in range(1, height + 1):
    h = max(i for i in range(a+1) if (a+i)**2 <= 2*a*a)
    for x, y, z in product(range(-h, h+1), repeat=3):
        if abs(x)+abs(y)+abs(z) <= a and gcd(a, x, y, z) == 1:
            qs.append((a, x, y, z))
qs.sort(key=lambda q: (sum(i*i for i in q), q))
N = np.array([sum(i*i for i in q) for q in qs], dtype=np.int64)
R = np.array([rotation(q) for q in qs], dtype=np.int64)
assert qs[0] == (1, 0, 0, 0)
assert np.all(R @ R.transpose(0, 2, 1) == N[:, None, None]**2 * np.eye(3, dtype=np.int64))
groups = np.r_[0, 1 + np.flatnonzero(N[1:] != N[:-1])]
ends = np.r_[groups[1:], len(N)]

def matrices(t):
    i, j, k = t
    A = np.array([[m, j, k-m], [i-m, m, k], [i, j-m, m]], dtype=np.int64)
    H = np.cross(A.T[[1, 2, 0]], A.T[[2, 0, 1]]).T
    D = int(A[:, 0] @ H[:, 0])
    assert np.array_equal(A.T @ H, D*np.eye(3, dtype=np.int64))
    return A, H, D

def rotated_minima(A):
    v = A @ Z
    # Rotation preserves Euclidean length; a shortest column gives this upper bound.
    v = v[:, (v*v).sum(axis=0) <= 3*(A*A).sum(axis=0).min()]
    return np.concatenate([np.abs(r @ v).sum(axis=1).min(axis=1)
                           for r in np.array_split(R, (len(R)+511)//512)])

best = {}
def record(key, value, t, idx):
    if key not in best or value > best[key][0]:
        best[key] = value, t, qs[idx]

counts = dict(shapes=0, tests=0, above=0, equal=0, improved_on_identity=0)
for i in range(m+1):
    for j in range(m-i+1):
        k = m-i-j
        t = i, j, k
        if t != min(t, (j, k, i), (k, i, j)):
            continue
        A, H, D = matrices(t)
        a2, h2 = (A*A).sum(axis=0), (H*H).sum(axis=0)
        # For |z_i| >= 5, use z_i = H_i dot Az / D, or A_i dot Hz / D.
        assert 3*max(int(a2.min()*h2.max()), int(h2.min()*a2.max())) < 25*D*D
        p, h = rotated_minima(A), rotated_minima(H)
        num, den = p*h, N*N*D
        if t == (8, 8, 8):
            assert (Fraction(int(p[0]), m), Fraction(m*int(h[0]), D)) == (2, Fraction(3,2))
        counts["shapes"] += 1
        counts["tests"] += len(N)
        counts["above"] += int(np.count_nonzero(num > 3*den))
        counts["equal"] += int(np.count_nonzero(num == 3*den))
        counts["improved_on_identity"] += int(np.count_nonzero(num > num[0]*N*N))
        record("identity", Fraction(int(num[0]), D), t, 0)
        # Compare unequal denominators as exact fractions; within each group N is constant.
        maxima = np.maximum.reduceat(num, groups)
        g = max(range(1, len(groups)),
                key=lambda g: Fraction(int(maxima[g]), int(den[groups[g]])))
        idx = int(groups[g] + num[groups[g]:ends[g]].argmax())
        value = Fraction(int(num[idx]), int(den[idx]))
        record("nonidentity", value, t, idx)
        if len(set(t)) > 1:
            record("nonidentity_asymmetric", value, t, idx)

print("simplex denominator", m, "quaternion height", height, "rotations", len(qs))
print(counts)
for key, (value, t, q) in best.items():
    A, H, D = matrices(t)
    S, n = np.array(rotation(q)), sum(b*b for b in q)
    L, K = [np.abs(S @ M @ Z).sum(axis=0) for M in (A, H)]
    lp, ld = Fraction(int(L.min()), n*m), Fraction(m*int(K.min()), n*D)
    assert lp*ld == value
    print(key, "uvw numerators", t, "q", q, "det(B)", Fraction(D,m**3),
          "lambda", lp, "dual lambda", ld, "product", value,
          "primal minimizers +/-", Z[:, L == L.min()].T.tolist(),
          "dual minimizers +/-", Z[:, K == K.min()].T.tolist())
```
