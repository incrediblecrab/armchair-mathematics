```python
from itertools import product, combinations
from collections import Counter
import sympy as sp

P = [(1, i) for i in (2, 3, 4)]
S = [(i, i) for i in (2, 3, 4)]
R = [v for v in product(range(1, 5), repeat=2) if v not in P + S]
V = P + S + R

def edge(u, v):
    if u == v:
        return 0
    rook = u[0] == v[0] or u[1] == v[1]
    switched = (u[0] == u[1]) != (v[0] == v[1])
    return int(rook ^ switched)

A = sp.Matrix([[edge(u, v) for v in V] for u in V])
def clique_count(k):
    return sum(all(edge(u, v) for u, v in combinations(c, 2))
               for c in combinations(V, k))

print("triangles, K4:", clique_count(3), clique_count(4))
print("degrees into remainder:", [sum(edge(v, r) for r in R) for v in P + S])
print("remainder edges:", sum(edge(u, v) for u, v in combinations(R, 2)))
print("principal-neighbor histogram in remainder:",
      sorted(Counter(sum(edge(r, p) for p in P) for r in R).items()))

p = sp.symbols("p2 p3 p4")
b = sp.symbols("b2 b3 b4")
z = sp.Symbol("z")
w = p + b + (z,) * 10
a, s, n = sum(p), sum(b), sum(w)
removed = sum(A[i, j] * w[i] * w[j] for i, j in combinations(range(16), 2) if j >= 6)

# On the six retained cells use the PSD correction with entries
# delta(color_i,color_j)-1/3, lifted to all vertices of each independent cell.
def gram3(i, j):
    return 3 * int(i % 3 == j % 3) - 1
norm9 = sum(w[i] * w[j] * (3*A[i, j] + gram3(i, j))**2
            for i, j in product(range(6), repeat=2))
H = sum(x*y for x, y in combinations(b, 2))
assert sp.expand(removed - (2*a*z + 4*s*z + 21*z*z)) == 0
assert sp.expand(4*(a+s)**2 - norm9 - 6*H) == 0
# Negative-eigenvalue interlacing gives s+(G) <= s+(F) + 2*removed.
gap9 = sp.expand(4*n*n - norm9 - 18*removed)
assert sp.expand(gap9 - (6*H + (44*a + 8*s)*z + 22*z*z)) == 0
print("certified: 4*n^2 - 9*s+(G) >= 6*H + (44*a+8*s)*z + 22*z^2")

# Balanced profile p_i=t-b_i: normalized integer quotient A*W/t = Q0 + Q1/t.
Q0 = A * sp.diag(1, 1, 1, *([0]*13))
Q1 = A * sp.diag(*([-x for x in b] + list(b) + [z]*10))
left = sp.Matrix([1]*3 + [0]*13)
right = sp.Matrix([1]*3 + [sum(A[i, :3])/sp.Integer(2) for i in range(3, 16)])
assert Q0*right == 2*right and left.T*Q0 == 2*left.T
assert Q0.rank() == 3 and Q0**2 != sp.zeros(16) and (Q0**2).rank() == 3
shift = sp.expand((left.T*Q1*right)[0] / left.dot(right))
print("Perron constant shift; coefficient of t in 4*n^2/9 - s+:",
      shift, sp.expand(80*z/3 - 4*shift))

# All four diagonal weights distinct. Isolate every quotient root over Q;
# the remaining blow-up eigenvalues are zero.
weights = (9, 8, 7, 2, 3, 4) + (1,)*10
poly = (A * sp.diag(*weights)).charpoly().as_poly()
lo = hi = 0
for (l, r), mult in poly.intervals(eps=sp.Rational(1, 10**10)):
    lo += mult * max(0, l)**2
    hi += mult * max(0, r)**2
print("example n, rational enclosure of s+, target:",
      sum(weights), (sp.floor(1000*lo)/1000, sp.ceiling(1000*hi)/1000),
      sp.Rational(4, 9)*sum(weights)**2)
```
