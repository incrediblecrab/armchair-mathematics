```python
import sympy as s
from math import prod

# Seek a uniform obstruction to the same top-three cover.
# y=P_n, v=P_{n-1}, n=(p-1)/2=-1/2 mod p.
# T=2(1-x^2)d/dx gives Ty=xy-v, Tv=y-xv, 3P_{n-2}=4xv-y.
# A cover forces x^(p-1)+1 to divide G=3P_n P_{n-1} P_{n-2}.
x, m = s.symbols("x m")
rows = [[0, -1, 4*x, 0]]  # G in the basis w_i=y^(3-i)v^i
for k in range(4):
    f = rows[-1]
    rows.append([s.expand(2*(1-x*x)*s.diff(f[j], x) + (3-2*j)*x*f[j]
                          + ((j+1)*f[j+1] if j < 3 else 0)
                          - ((4-j)*f[j-1] if j else 0))
                 for j in range(4)])
M = s.Matrix(rows)
minors = [s.expand((-1)**i * M.minor_submatrix(i, 0).det())
          for i in []]  # signed maximal minors computed below
minors = [(-1)**i * M.extract([j for j in range(5) if j != i], range(4)).det(method="domain-ge")
          for i in range(5)]
common = s.gcd_list(minors)
A = [s.cancel(t/common).expand() for t in minors]
assert all(s.expand(t) == 0 for t in (s.Matrix([A])*M))
print("Primitive annihilator sum A[k] T^k, A in ascending k:")
print([s.factor(a) for a in A])
B = max(int(s.degree(a, x)) + k for k, a in enumerate(A) if a != 0)
I = s.factor(sum(s.LC(s.Poly(a, x)) * (-2)**k * prod(m+j for j in range(k))
                 for k, a in enumerate(A) if a != 0 and s.degree(a, x)+k == B))
special = s.factor(I.subs(m, -s.Rational(7,2)))
print("Degree shift B:", B, "leading coefficient on x^m:", I)
print("At m=n-3=-7/2 mod p:", special,
      "numerator factors:", s.factorint(abs(int(s.numer(special)))))
# If G=(1+x^(p-1))H, H is odd, deg H=n-3. L(G)=L(H)+x^p L(H/x).
# Thus L(H)=0 whenever deg(H)+B<p, contradicting its nonzero leading term.
print("Primes needing a separate check:",
      [p for p in s.primerange(5, max(10, 2*B+5)) if p%4 == 1
       and ((p-1)//2 < 3 or (p-1)//2-3+B >= p)],
      "plus any p=1 mod 4 dividing numerator/denominator above.")
```
