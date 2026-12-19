```python
import sympy as s
from itertools import product

# Test a certificate for every parameter, not only the finite grid.
k, j, h, T = s.symbols("k j h T", positive=True)
p = 1 - 1/k
q = 1 - 1/(k+j)
A, B, C, U, L = s.symbols("A B C U L", nonnegative=True)

# Join comparison: replace each diagonal adjacency block by its PSD positive
# part. This can only increase positive energy. The new squared Frobenius
# norm is the trace of the square of the 2x2 comparison matrix with diagonal
# sqrt(s_H^+), sqrt(s_F^+) and off-diagonal sqrt(h*T). Its least eigenvalue
# is at most that of the comparison matrix, by compression to constant vectors.
# Thus it suffices to bound the Perron root of this 2x2 matrix.
d1 = q*(h+T) - p*h
d2 = q*(h+T) - (1-1/j)*T
det = s.factor(d1*d2 - h*T)
assert s.simplify(d1 - q*T - j*h/(k*(k+j))) == 0
assert s.simplify(d2 - q*h - k*T/(j*(k+j))) == 0
assert s.simplify(det - q*(j*h-k*T)**2/(k*j*(k+j))) == 0
print("Join comparison determinant:", det)

# For the unjoined core, A,B,C are whole layer sizes (including all indices).
# Deleting the apex leaves a k-colorable graph. Negative interlacing gives
# s+ <= p^2*(h-U)^2 + 2*L*U. Only examine survivors of this deletion test.
assert s.expand(p**2*h**2 - p**2*(h-U)**2 - 2*L*U
                - U*(p**2*(2*h-U)-2*L)) == 0

D = L**2 - L*U + U**2
for name, mass, last, twice_edges, remainder in (
    ("one", A+B+U, B, p*(A**2+2*A*B)+2*B*U,
     2*p*A*U + (1-3/k)*B*U),
    ("two", A+B+C+U, C, p*(A**2+2*A*B+2*B*C)+2*C*U,
     p*(B**2+2*A*C+2*(A+B)*U) + (1-3/k)*C*U),
):
    diff = p*mass**2 - twice_edges - p*D.subs(L,last)
    assert s.simplify(diff - remainder) == 0
    print(name, "layer: nonnegative edge-deficit remainder for k>=3:", remainder)

# k>=3 gives p^2 >= 4/9, so survivors satisfy 9L+2U > 4h.
# Obtain the needed edge deficit using an exact square.
assert s.expand(412*D - 3*(9*L+2*U)**2 - (13*L-20*U)**2) == 0
deficit = s.Rational(3*16,412)
assert deficit > s.Rational(1,9)
assert s.simplify(k/(k+1)*p*(1-1/k**2) - p**2) == 0
print("Survivor deficit D/h^2 >", deficit, "; margin over 1/9 =", deficit-1/s.Integer(9))
print("k>=3 survivors: (k+1)-colorability gives s+ <= k/(k+1) * 2m < p^2*h^2.")
print("k=2 cores are triangle-free before the join, covered by the supplied Theorem 3.1 argument.")

# Independently finish the 35 one-layer grid cases not settled by the first
# run's combinatorial tests, using all positive roots with multiplicities.
x = s.symbols("x")
sizes = (1,2,4,8,16,32)
certified = 0
largest_upper = 0
for K,a,b,t,u in product((2,3,4,5,8,16),sizes,sizes,sizes,sizes):
    r, n, d = K+1, t+K*(a+b)+u, t+K*b
    target = (r-1)**2*n**2
    if 2*d*r*r <= (r-1)**2*(2*n-u):
        continue
    E = 2*t*(n-t) + K*(K-1)*(a*a+2*a*b) + 2*K*b*u
    if E*r**3 <= (r+1)*target:
        continue
    cut = min(2*u*d, 2*a*(t+(K-1)*(a+b)), 2*K*b*(t+(K-1)*a+u))
    if r*((r-1)*E+cut) <= target:
        continue
    Q = s.Matrix([[0,K*a,K*b,u], [t,(K-1)*a,(K-1)*b,0],
                  [t,(K-1)*a,0,u], [t,0,K*b,0]])
    upper = 0
    for f, mult in ((Q.charpoly(x).as_poly(),1),(s.Poly(x*x+a*x-a*b,x),K-1)):
        intervals = f.intervals(eps=s.Rational(1,10**8))
        assert sum(e for _,e in intervals) == f.degree()
        upper += sum(mult*e*max(0,hi)**2 for (lo,hi),e in intervals)
    assert r*r*upper < target
    largest_upper = max(largest_upper,r*r*upper/target)
    certified += 1
assert certified == 35
print("Residual quartic cases exactly certified:", certified,
      "; all normalized scores <=", s.ceiling(largest_upper*10**9), "/ 10^9")
```
