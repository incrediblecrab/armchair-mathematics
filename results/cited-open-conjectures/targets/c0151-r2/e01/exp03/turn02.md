```python
from itertools import combinations
from math import comb
import sympy as s

x = s.symbols("x")
u, v, w = t = s.symbols("u v w", positive=True)

# Replace each vertex by an independent set: u copies in the radius-one
# ball, v in layer 2, w in the rest. Internal s+ scales quadratically
# within each block; crossing edge counts scale by the two factors.
for d in (4, 5, 6):
    groups = [[] for _ in range(3)]
    for i in range(1 << d):
        k = i.bit_count()
        groups[0 if k <= 1 else 1 if k == 2 else 2].append(i)
    def edge(i, j):
        return 1 <= (i ^ j).bit_count() <= 2
    sizes = list(map(len, groups))
    U = d**2 * u**2
    for j in (1, 2):
        P = groups[j]
        if d == 4:
            A = s.Matrix([[int(edge(i, k)) for k in P] for i in P])
            internal = sum(m*z*z for z, m in A.eigenvals().items() if z > 0)
        else:
            internal = 2*sum(edge(i, k) for i, k in combinations(P, 2))
        U += internal*t[j]**2
    for i, j in combinations(range(3), 2):
        e = sum(edge(a, b) for a in groups[i] for b in groups[j])
        U += 2*e*t[i]*t[j]
    # Iterated two-block bound with S(M)^2 <= ||M||_F^2 gives s+ <= U.
    n = sum(a*b for a, b in zip(sizes, t))
    gap = s.Poly((s.Rational(d, d+1)*n)**2 - U, *t)
    assert all(c > 0 for c in gap.coeffs())
    print("d =", d, "weighted squared-gap lower bound =", gap.as_expr())

# Uniform-in-d rational certificate: the largest of the four density
# bounds for d >= 6 is at most its maximum at d=6.
d = s.symbols("d", integer=True, positive=True)
L, D = d*(d-1)/2, d*(d+1)/2
R = 2**d-1-d-L
assert s.simplify(R.subs(d, d+1)-2*R-L) == 0
assert R.subs(d, 6) == 2*D.subs(d, 6)
assert s.factor(2*D-D.subs(d, d+1)) == (d-2)*(d+1)/2
f = 2*(d-2)/L
print("layer density f(d)-f(d+1) =", s.factor(f-f.subs(d, d+1)))
bounds = [f, s.S.Half, 3/(d+1), 6/L]
peak = max(z.subs(d, 6) for z in bounds)
print("d >= 6: common density ceiling =", peak,
      "; minimum c² minus ceiling =", s.Rational(36, 49)-peak)

# Folded odd cube: quotient Q_d by antipodes. Choose representatives
# with top bit zero; its last coordinate flip complements all other bits.
for d0 in (3, 5, 7):
    n = 1 << (d0-1)
    steps = {1 << i for i in range(d0-1)} | {n-1}
    A = s.Matrix(n, n, lambda i, j: int((int(i) ^ int(j)) in steps))
    tri6 = (A**3).trace()
    spec = {d0-2*j: comb(d0, j) for j in range(0, d0+1, 2)}
    assert s.Poly(A.charpoly(x).as_expr(), x) == s.Poly(
        s.prod((x-z)**m for z, m in spec.items()), x)
    omega = n if d0 == 3 else 2
    assert (d0 == 3 and len(steps) == n-1) or (tri6 == 0 and len(steps) > 0)
    sp = sum(m*z*z for z, m in spec.items() if z > 0)
    print("folded d =", d0, "tr(A³) =", tri6, "omega =", omega,
          "s+ =", sp, "bound² =", (n*(1-s.Rational(1, omega)))**2)
```
