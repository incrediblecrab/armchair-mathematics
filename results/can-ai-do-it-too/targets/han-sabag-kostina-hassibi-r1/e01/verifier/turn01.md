```python
import itertools
import sympy as s

B = s.diag(s.Rational(1, 2), s.Rational(2, 3))
H = s.diag(2, 1)
Pi = s.diag(s.Rational(5, 4), s.Rational(3, 5))
G = s.Matrix([[9, 5], [4, 6]])

def solve23(P, G):
    W = (s.eye(2) + H*P*H).inv()
    F = B*G.T*G*B - G.T*W*G
    return s.Matrix(2, 2, lambda j, k:
                    s.factor(F[j, k] / (1 - B[j, j]*B[k, k])))

J = solve23(Pi, G)
print("dense J:", J, "leading minors:", J[0, 0], J.det(), "trace:", Pi.trace())

p = s.symbols("p1 p2", real=True)
domain = s.Interval(0, s.oo)
bounds = []
for rows in itertools.product(range(2), repeat=2):
    # Every Gamma on this support is U*D for invertible diagonal D.
    # Since D commutes with B, its solution is D*solve23(P,U)*D.
    U = s.Matrix(2, 2, lambda i, j: int(rows[j] == i))
    K = solve23(s.diag(*p), U)
    bound = 0
    for i in range(2):
        cols = [j for j in range(2) if rows[j] == i]
        block = K.extract(cols, cols)
        allowed = domain
        minors = []
        for m in range(1, len(cols) + 1):
            minor = s.factor(block[:m, :m].det())
            minors.append(minor)
            allowed = allowed.intersect(s.solve_univariate_inequality(
                minor > 0, p[i], relational=False, domain=domain))
        print("assignment", tuple(r+1 for r in rows), "row", i+1,
              "leading minors", minors, "power interval", allowed)
        bound += allowed.inf
    bounds.append(bound)
print("assignment trace infima:", bounds)
print("sparse infimum minus dense witness trace:", min(bounds) - Pi.trace())
```
