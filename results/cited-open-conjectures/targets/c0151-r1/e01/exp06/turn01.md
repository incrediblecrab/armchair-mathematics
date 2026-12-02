```python
import sympy as s

x = s.symbols("x")
N, q, w, T, P, M, B = s.symbols("N q w T P M B", positive=True)
product_P = (q - 1)**2 * P + (q - 1) * M
slack = (q - 1)**2 * (B - P) + (q - 1) * (B - M) + q * B
assert s.expand(q**2 * B - product_P - slack) == 0
print("Product slack:", slack)
print("N^2/4 - Rayleigh upper bound on M:", s.factor(N**2/4 - (T - (T/N)**2)))
print("Clique threshold minus N^2/4:", s.factor(N**2 * (1 - 1/w)**2 - N**2/4))

a, b, c = s.symbols("a b c", positive=True, integer=True)
# Cells 0..6: original cycle; 7..13: shadows; 14: apex.
A = s.zeros(15)
def edge(i, j):
    A[i, j] = A[j, i] = 1

for i in range(7):
    j = (i + 1) % 7
    edge(i, j)
    edge(i, 7 + j)
    edge(j, 7 + i)
    edge(7 + i, 14)

assert (A**3).trace() == 0 and A[0, 1] == 1
sizes = [a]*7 + [b]*7 + [c]
Q = A * s.diag(*sizes)  # Cell-constant adjacency action; remaining eigenvalues are zero.
n = sum(sizes)
t = s.expand((Q**2).trace())
print("Mycielski blow-up: omega=2, N =", n, ", 2m =", t)

# Disjoint induced subgraphs. Their negative unit eigenvectors are orthogonal
# after extension by zero, so their squared negative Rayleigh quotients add
# to a lower bound on s^- of the full adjacency matrix.
path = [0, 1, 2]
star = list(range(7, 15))
f = s.factor(Q.extract(path, path).charpoly(x).as_expr())
g = s.factor(Q.extract(star, star).charpoly(x).as_expr())
assert s.expand(f - x*(x**2 - 2*a**2)) == 0
assert s.expand(g - x**6*(x**2 - 7*b*c)) == 0
upper = s.expand(t - 2*a**2 - 7*b*c)
certificate = (7*b - a - c)**2 + 12*a*c
assert s.expand(n**2 - 4*upper - certificate) == 0
print("Induced quotient characteristic polynomials:", f, ";", g)
print("s+ <=", upper, "; N^2 - 4*(upper bound) =", certificate)

# Independent exact spectrum check for a base with 2m > N^2/4 and its K3 product.
params = {a: 3, b: 1, c: 1}
H = Q.subs(params)
F = H.charpoly(x).as_poly()
G = s.kronecker_product(H, s.ones(3) - s.eye(3)).charpoly(x).as_poly()
expected = 2**F.degree() * F.as_expr().subs(x, x/2) * F.as_expr().subs(x, -x)**2
assert G == s.Poly(expected, x)

def positive_square_enclosure(poly):
    lo = hi = s.Integer(0)
    for (left, right), mult in poly.intervals(eps=s.Rational(1, 10**7)):
        if right <= 0:
            continue
        assert left >= 0
        lo += mult * left**2
        hi += mult * right**2
    return s.floor(100*lo)/100, s.ceiling(100*hi)/100

for name, poly, order in [("H(3,1,1)", F, 29), ("H(3,1,1) x K3", G, 87)]:
    lo, hi = positive_square_enclosure(poly)
    threshold = s.Rational(order**2, 4)
    assert hi < threshold
    print(name, ": exact enclosure", lo, "<= s+ <=", hi, "; threshold =", threshold)
```
