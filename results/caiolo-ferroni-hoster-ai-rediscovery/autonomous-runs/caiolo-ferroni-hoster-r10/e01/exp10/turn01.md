```python
from math import comb, gcd
from itertools import product
from functools import lru_cache
import numpy as np
import sympy as sp

bt = [(0, 0), (0, 1), (1, 0), (0, 2), (1, 1), (0, 3), None]
br = [0, 1, 2, 2, 3, 3, 4]
types = sorted(((i, j) for i, j in product(range(7), repeat=2)
                if br[i] + br[j] < 7), key=lambda t: br[t[0]] + br[t[1]])
ranks = [br[i] + br[j] for i, j in types] + [7]
types.append((6, 6))

@lru_cache(None)
def branch(m, q):
    def count(s, t):
        if s is None:
            return int(t is None)
        a, b = s
        if t is None:
            return comb(m, a) * comb(m-a, b) * q**b
        i, j = t
        if a > i:
            return 0
        return comb(i, a) * sum(comb(i-a, c)*q**c*comb(j, b-c)
                                for c in range(min(i-a, b)+1))
    return [[count(s, t) for t in bt] for s in bt]

@lru_cache(None)
def gamma(m, q, n, p):
    A, B = branch(m, q), branch(n, p)
    cols = []
    for k, (i, j) in enumerate(types):
        cols.append([(s, ranks[k]-ranks[s], A[a][i]*B[b][j])
                     for s, (a, b) in enumerate(types[:k]) if A[a][i]*B[b][j]])
    def H(x):
        # Props. 4.6-4.7: invert F*^{-1} and multiply by sign-twisted zeta^rev.
        inv = [(-1)**d * sum(x**j for j in range(d+1)) for d in range(8)]
        F = [1]
        for col in cols[1:]:
            F.append(-sum(F[s]*w*inv[d] for s, d, w in col))
        return F[-1] + sum(F[s]*w*(-x)**d for s, d, w in cols[-1])
    a, d, u, v = H(0), -H(-1), H(1), H(-2)
    b, rem = divmod(u-v-63*a-9*d, 18)
    assert rem == 0
    c, rem = divmod(u-64*a-16*b-d, 4)
    assert rem == 0 and H(2) == 729*a+162*b+36*c+8*d
    return a, b, c, d

def disc(g):
    a, b, c, d = g
    return b*b*c*c - 4*a*c**3 - 4*d*b**3 - 27*a*a*d*d + 18*a*b*c*d

for args in [(3,3,4,11), (3,31,17,3), (3,3,3,3)]:
    g = gamma(*args)
    assert g == gamma(*args[2:], *args[:2])
    print("sample (m,q,n,p), gamma ascending, discriminant:", args, g, disc(g))

# Each projected flag uses at most three lines before its first whole-branch
# flat; a fixed line contributes at most one choice of a point. Thus gamma
# has degree at most three separately in each of m,q,n,p.
z = sp.symbols("z")
for m, q, n in [(3,31,17), (11,3,3)]:
    vals = [gamma(m,q,n,3+i) for i in range(4)]
    gs = [sp.Poly(sp.interpolate([(i, vals[i][k]) for i in range(4)], z), z)
          for k in range(4)]
    assert tuple(g.eval(98) for g in gs) == gamma(m,q,n,101)
    D = disc(gs)
    print("slice", (m,q,n), "p=3+z; gamma in ascending powers of z:",
          [list(reversed(g.all_coeffs())) for g in gs])
    print("disc degree, disc(0), distinct roots in z>=0:",
          D.degree(), D.eval(0), D.count_roots(0, sp.oo))

seed = np.empty((4,4,4,4,4), dtype=object)
for I in product(range(4), repeat=4):
    seed[I] = gamma(*(3+i for i in I))

def axis_map(arr, mat, axis):
    return np.moveaxis(np.tensordot(mat, np.moveaxis(arr, axis, 0),
                                   axes=(1,0)), 0, axis)

def diffmat(n):
    return np.array([[(-1)**(i-j)*comb(i,j) if j <= i else 0
                      for j in range(n)] for i in range(n)], dtype=object)

def tensor_map(arr, mat):
    for axis in range(4):
        arr = axis_map(arr, mat, axis)
    return arr

# Try to certify three disjoint negative root intervals throughout the
# parameter orthant with just two rational sign evaluations.
mono6 = np.array([[6,0,0,0], [-11,18,-9,2], [6,-15,12,-3], [-1,3,-3,1]],
                 dtype=object)
for label, mat in [("shifted monomials times 6^4", mono6),
                   ("shifted binomial basis", diffmat(4))]:
    G = np.moveaxis(tensor_map(seed, mat), -1, 0)
    print(label, "gamma coefficient minima:", [min(v.flat) for v in G])
    pos, neg = [], []
    for h in range(2, 70):
        for u in range(1, h):
            v = h-u
            if gcd(u,v) != 1:
                continue
            V = v**3*G[0] - u*v*v*G[1] + u*u*v*G[2] - u**3*G[3]
            if min(V.flat) >= 0 and V[0,0,0,0] > 0:
                pos.append((u,v,min(V.flat),V[0,0,0,0]))
            if max(V.flat) <= 0 and V[0,0,0,0] < 0:
                neg.append((u,v,max(V.flat),V[0,0,0,0]))
    pair = next(((a,b) for a in pos for b in neg if a[0]*b[1]>b[0]*a[1]), None)
    print(label, "outer positive, inner negative at t=-u/v (u,v,extremum,constant):", pair)

# The discriminant has coordinate degrees <=12. Its entire multivariate
# Newton expansion is therefore recovered on the 13^4 integer grid.
extrap = np.array([[comb(i,j) if j<=i else 0 for j in range(4)]
                   for i in range(13)], dtype=object) @ diffmat(4)
grid = tensor_map(seed, extrap)
assert tuple(grid[8,1,7,10]) == gamma(11,4,10,13)
Dgrid = disc(np.moveaxis(grid,-1,0))
N = tensor_map(Dgrid, diffmat(13))
print("disc grid min, negative, zero:", min(Dgrid.flat), (Dgrid<0).sum(), (Dgrid==0).sum())
print("disc Newton coeffs: count, min, origin, negative, zero:",
      N.size, min(N.flat), N[0,0,0,0], (N<0).sum(), (N==0).sum())
if (Dgrid<0).any():
    I = tuple(map(int, np.argwhere(Dgrid<0)[0]))
    print("counterexample parameters, gamma, discriminant:",
          tuple(3+i for i in I), tuple(grid[I]), Dgrid[I])
```
