```python
from collections import Counter
from itertools import product
import sympy as s

q = [1]*9 + [4]*3 + [6]*3 + [10, 13]
t = s.symbols("t")
n = len(q) - 1
V = (-s.Matrix(q[1:])).row_join(s.eye(n))  # columns in the quotient basis
W = V.col_join(s.ones(1, n+1))             # height-one simplex generators
h = s.eye(n+1)[:, -1]
assert V*s.Matrix(q) == s.zeros(n, 1)
index = abs(int(W.det()))

L = s.Matrix([[1, 0, 0], [1, 2, 0], [1, 0, 2]])
R = L.inv()*s.diag(-1, 1, 1)*L
sigma = s.diag(R, s.eye(n+1))
I = s.eye(sigma.rows)
assert sigma != I and sigma**2 == I and all(a.is_Integer for a in sigma)

corners = [L.inv()*s.Matrix(c) for c in product((-1, 1), repeat=3)]
vertices = [p.col_join(s.zeros(n, 1)).col_join(s.ones(1, 1)) for p in corners]
vertices += [s.zeros(3, 1).col_join(W[:, j]) for j in range(W.cols)]
X = s.Matrix.hstack(*vertices)
vertex_set = {tuple(p) for p in vertices}
assert all(a.is_Integer for a in X) and X.rank() == I.rows
assert {tuple(sigma*p) for p in vertices} == vertex_set
# Strictly positive weights on every vertex certify relative interior.
weights = s.Matrix([sum(q)]*8 + [8*a for a in q])
origin = I[:, -1]
assert X*weights == sum(weights)*origin and sigma*origin == origin

# Enumerate the simplex cone's half-open box using its actual ray matrix.
# Distinct representatives numbering |det W| certify exhaustive enumeration.
u = W.inv()*h
box = set()
ages = Counter()
for k in range(index):
    f = (k*u).applyfunc(lambda a: a - s.floor(a))
    p = W*f
    assert all(a.is_Integer for a in p)
    box.add(tuple(p))
    ages[int(p[-1])] += 1
assert len(box) == index
A = sum(count*t**j for j, count in ages.items())
ES_S = A/(1-t)**W.cols  # independent nonnegative integer shifts of each ray

# The fiber of dP over a cube point of sup norm r is (d-r)S.
# On shell r>0 all three coordinates have parity r, so its size is
# (r+1)^3-(r-1)^3. On the fixed shell x=0, odd r is impossible;
# even r contributes (r+1)^2-(r-1)^2.
for r in range(1, 8):
    shell = [p for p in product(range(-r, r+1), repeat=3)
             if max(map(abs, p)) == r and len({a % 2 for a in p}) == 1]
    assert len(shell) == 6*r*r+2
    assert sum(x == 0 for x, y, z in shell) == (0 if r % 2 else 4*r)
shell_e = 1 + 6*t*(1+t)/(1-t)**3 + 2*t/(1-t)
shell_s = 1 + 8*t**2/(1-t**2)**2

E, F = [s.cancel((I-t*g).det()*shell*ES_S)
        for g, shell in [(I, shell_e), (sigma, shell_s)]]
print("dimension, simplex index, cube action:", X.rank()-1, index, R.tolist())
print("box height counts:", [ages[j] for j in range(max(ages)+1)])
print("character denominators after cancellation:", s.denom(E), s.denom(F))
if s.denom(E) == s.denom(F) == 1:
    E, F = s.Poly(E, t), s.Poly(F, t)
    for name, P in [("trivial", (E+F).as_expr()/2), ("sign", (E-F).as_expr()/2)]:
        P = s.Poly(P, t)
        coeffs = [P.nth(j) for j in range(P.degree()+1)]
        print(name, coeffs, "effective:", all(a.is_Integer and a >= 0 for a in coeffs))
    print("degree 10 (identity, involution, trivial multiplicity):",
          E.nth(10), F.nth(10), (E.nth(10)+F.nth(10))/2)
```
