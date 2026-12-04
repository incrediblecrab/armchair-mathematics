```python
import itertools as it
import math
import sympy as s

I = s.eye(3)
omega = (-1 + s.I*s.sqrt(3))/2
phase = [1, omega, s.conjugate(omega)]
U = s.Matrix(3, 3, lambda i, j: phase[i*j % 3]/s.sqrt(3))
clean = lambda M: M.applyfunc(s.expand)
assert clean(U*U.H) == I

y = s.symbols("y0:3", real=True)
w = s.symbols("w0:3", real=True)
z = s.symbols("z", real=True)
B = I.row_join(U)
H = clean(B*s.diag(*y, *w)*B.H)
def elem(v, k):
    return sum(s.prod(a) for a in it.combinations(v, k))

# A choice of 3 columns with k Fourier columns uses a complementary
# k-by-k Fourier minor. Check every coefficient, not just their sums.
cb = 0
counts = [0]*4
for J in it.combinations(range(6), 3):
    k = sum(j >= 3 for j in J)
    minor = B[:, list(J)].det()
    coeff = s.expand(minor*s.conjugate(minor))
    assert coeff == s.Rational(1, math.comb(3, k))
    cb += coeff*s.prod((y+w)[j] for j in J)
    counts[k] += 1
q = sum(elem(y, 3-k)*elem(w, k)/math.comb(3, k) for k in range(4))
assert s.expand(H.det() - q) == s.expand(cb - q) == 0

A, C = H.applyfunc(s.re), H.applyfunc(s.im)
R = A.row_join(-C).col_join(C.row_join(A))
T = I.row_join(s.I*I).col_join(I.row_join(-s.I*I))
assert R == R.T and T.det() != 0
assert clean(T*R - s.diag(H, H.conjugate())*T) == s.zeros(6)
assert R.subs(dict.fromkeys(y+w, 1)) == 2*s.eye(6)
spec = dict.fromkeys(w, z)
assert H.subs(spec) == s.diag(*(v+z for v in y))
assert s.expand(q.subs(spec) - s.prod(v+z for v in y)) == 0
print("Cauchy–Binet counts:", counts, "; squared minors: 1, 1/3, 1/3, 1")
print("Real symmetric pencil: det R = q²; R(1,...,1) = 2I; q(y,z,z,z) = ∏(y_i+z)")

# Size 4: dephase two rows with unit phases so their entries are
# (1/2, r_j/2) in column j. Squared minors are |r_j-r_k|²/16.
dist2 = 16*s.Rational(1, 6)
G = s.Matrix(3, 3, lambda j, k: 1 if j == k else 1-dist2/2)
assert G.det() == s.Rational(16, 27)
print("Any three dephased unit points would have real Gram determinant",
      G.det(), "but three planar vectors have Gram determinant zero.")
```
