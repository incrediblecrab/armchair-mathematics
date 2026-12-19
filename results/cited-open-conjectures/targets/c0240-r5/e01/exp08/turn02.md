```python
from fractions import Fraction
from itertools import product
from math import prod
import sympy as sp

# Fix a longest window of length L and count translates of D containing it.
# There are m long components, of lengths L+u_i, and r short ones, of
# lengths t_j. Write U=sum(u_i), X=2^L, and Y_j=2^t_j.
# The number of containing translates (counting shifts) is m+U.
# For each translate, count all omissions supported in any of its windows
# of length <=L. A long component contributes X-1+u_i*X/2 nonempty
# omissions; a short one contributes Y_j-1. All shifts share the 2^L
# subsets of the anchor itself, so the union bound after removing them is
# N <= X + (m+U)*(A+U*X/2), A=(m-1)*(X-1)+sum(Y_j-1).
# In the basis 1,U,binom(U,2), these coefficients are C0,C1,C2 below.
# If all three are <= T, then N <= T*2^U for every integer U>=0.

x, y, z = sp.symbols("x y z")
checks = 0
for minL in (1, 2):
    for c in (2, 3):
        for m in ((c,) if minL == 1 else range(1, c+1)):
            r = c-m
            variables = (x, y, z)[:1+r]
            X = 2**minL + x
            Y = [2+v for v in variables[1:]]
            A = (m-1)*(X-1) + sum(v-1 for v in Y)
            C = [X+m*A, A+sp.Rational(m+1, 2)*X, X]
            scale = X**m * prod(Y)
            origin = dict.fromkeys(variables, 0)
            ratio = (C[0]/scale).subs(origin)
            # Nonnegative polynomial coefficients certify the inequalities
            # on the entire nonnegative orthant, not just a finite grid.
            polys = [sp.Poly(ratio*scale-a, *variables) for a in C]
            assert all(b >= 0 for p in polys for b in p.coeffs())
            checks += len(polys)
            print("L >=", minL, "components", c, "long", m,
                  "certified N/2^|D| <=", ratio,
                  "constant slacks", [p.TC() for p in polys])
print("Polynomial inequalities certified:", checks)

def verify(n, points, clusters):
    full = (1 << n)-1
    D = sum(1 << x for x in points)
    def rot(s, t):
        t %= n
        return ((s << t) | (s >> (n-t))) & full
    shifts = [rot(D, t) for t in range(n)]
    E, P, windows = [], [], set()
    for a, width, length in clusters:
        P.append({(a+i) % n for i in range(width)})
        E.append({i for i in range(n) if rot((1 << length)-1, i) & ~D == 0})
        windows.update(rot((1 << length)-1, i) for i in P[-1])
    def diff(A, B):
        return {(a-b) % n for a in A for b in B}
    bad = sum(not diff(P[j], P[i]) <= diff(E[j], E[i])
              for i, j in product(range(len(P)), repeat=2))
    omissions = {0}
    for w in windows:
        s = w
        while s:
            omissions.add(s)
            s = (s-1) & w
    failures = sum(not any((a | b) & ~d == 0 for d in shifts)
                   for a, b in product(omissions, repeat=2))
    assert bad == failures == 0
    N = len(omissions)
    print("n,D,clusters:", n, points, clusters, "N,target,ratio:",
          N, 2**len(points), Fraction(N, 2**len(points)),
          "failed inclusions / ordered omission pairs:", bad, failures)

verify(7, [0,1,3], [(i,1,1) for i in range(7)])
verify(13, [0,2,5,6], [(i,2,1) for i in range(0,12,2)]+[(12,1,1)])
verify(9, [0,1,3,4], [(i,1,2) for i in (0,3,6)] +
       [(i,2,1) for i in (0,3,6)] + [(0,1,1)])
```
