```python
from math import factorial
import numpy as np
import sympy as sp

# Padded row lengths of intermediate strict partitions, in the largest interval.
mu = (8, 1, 0, 0, 0)
top = (31, 8, 6, 4, 2)
dims = tuple(b - a + 1 for a, b in zip(mu, top))
rows = [x + a for x, a in zip(np.ogrid[tuple(slice(n) for n in dims)], mu)]
valid = np.ones(dims, dtype=bool)
for a, b in zip(rows, rows[1:]):
    valid &= (a > b) | ((a == 0) & (b == 0))

# C_h(x) counts chains mu=x_0 < ... < x_h=x. A rectangular prefix sum
# includes all weak predecessors; subtract the old array to exclude equality.
ends = [(2 + E, 7, 6, 4, 2) for E in range(22)]
C = np.zeros(dims, dtype=object)
C[(0,) * 5] = 1
chains = [[] for _ in ends]
D = sum(top) - sum(mu)
for h in range(1, D + 1):
    ZC = C
    for axis in range(5):
        ZC = ZC.cumsum(axis=axis)
    C = ZC - C
    C[~valid] = 0
    for counts, end in zip(chains, ends):
        counts.append(int(C[end]))

# Threshold ideals of a filling give F_E(t) = sum_h C_h binom(t,h).
S = []
for E, counts in enumerate(chains):
    d = 21 + E
    assert counts[0] == 1 and counts[d-1] > 0 and not any(counts[d:])
    S.append(sum(sp.Rational((-1)**i * c, i+1) for i, c in enumerate(counts)))
print("Strict-chain slopes (E, S_E):", list(enumerate(S)))
print("Strictly positive and decreasing:", all(a > b > 0 for a, b in zip(S, S[1:])))

# Independently check all ordinary coefficients on exactly the fitted arms.
fall = [1]
scale = factorial(D)
scaled = [[0] * (D + 1) for _ in ends]
for h in range(1, D + 1):
    fall = [x - (h-1)*y for x, y in zip([0]+fall, fall+[0])]
    for E, counts in enumerate(chains):
        w = counts[h-1] * (scale // factorial(h))
        for j, a in enumerate(fall):
            scaled[E][j] += w*a
print("Nonpositive nonconstant coefficients (E, degree, value):",
      [(E, j, sp.Rational(row[j], scale)) for E, row in enumerate(scaled) if E
       for j in range(1, 22+E) if row[j] <= 0])
assert all(sp.Rational(row[1], scale) == s for row, s in zip(scaled, S))

# Fit without using the prediction or the unextended core (E=0).
M = sp.Matrix([[sp.Rational(factorial(j)*factorial(E), factorial(j+E+1))
                for j in range(21)] for E in range(1, 22)])
h = M.inv() * sp.Matrix(S[1:])
assert M*h == sp.Matrix(S[1:])
v = sp.symbols("v")
H = sum(c*v**j for j, c in enumerate(h))
pred = (1-v)**7 * v**4 * (1+3*v+6*v**2+9*v**3-18*v**4)
print("Recovered h_0,...,h_20:", list(h))
print("H:", sp.factor(H))
print("Coefficient discrepancies:", sp.Poly(H-pred, v).as_dict())
print("Midpoint:", H.subs(v, sp.Rational(1,2)))
print("Held-out E=0 moment minus chain slope:", sum(c/(j+1) for j,c in enumerate(h))-S[0])

A, B = v**2*(1-v)**7, v**4*(1-v)**5
tests = [H, H-A, H-B]
print("Sign-test factorizations:", [sp.factor(f) for f in tests])
# Isolate the union of roots, then sample each complementary component exactly.
union = sp.Poly(sp.prod(tests), v).sqf_part()
roots = union.intervals(inf=0, sup=1, eps=sp.Rational(1,10**6))
print("Isolating intervals for distinct roots on [0,1]:", roots)
cuts = [(sp.S.Zero, sp.S.Zero)] + [ab for ab, _ in roots] + [(sp.S.One, sp.S.One)]
for (_, a), (b, _) in zip(cuts, cuts[1:]):
    if a < b:
        x = (a+b)/2
        print("sample, signs of (H, H-A, H-B):", x, [sp.sign(f.subs(v,x)) for f in tests])
print("Endpoint values (H,A,B):", [[f.subs(v,x) for f in (H,A,B)] for x in (0,1)])
```
