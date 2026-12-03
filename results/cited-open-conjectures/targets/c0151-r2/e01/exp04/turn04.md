```python
import sympy as s

Q = s.Rational
y, z, L = s.symbols("y z L", real=True)
g, q = Q(2, 3), Q(17, 36)
x = 1-y-z

# Eliminate z between the two cut tests for the unmatched r=3 case.
# h >= 0 certifies the cut at the last layer; K >= 0 certifies the hub cut.
h = s.expand(54*((g-g*x)*(g-q*y)-y*(g*x+z)))
a2 = g**2*(1-z)**2-Q(4,27)*y**2
K = s.expand((g-y*z/g)**2-a2)
k0 = Q(4,27)*y**2-2*(y-g**2)*z
assert s.factor(K-k0-(y-g**2)*(1+y/g**2)*z**2) == 0
assert s.factor(h-y*(19*y-12)-(24-35*y)*z) == 0

# For g² <= y <= 24/35 this is a nonnegative combination of the
# two margins, strictly positive, so both cuts cannot fail.
certificate = s.factor((24-35*y)*k0+2*(y-g**2)*h)
assert s.factor(certificate-2*y*((443*y-252)**2+288)/(27*443)) == 0
print("r=3 cut-elimination certificate:", certificate)
# For y >= 24/35, h is minimized at z=1-y.
assert s.expand(216*h.subs(z,1-y)-(108*y-71)**2) == 143
print("Large-y certificate: 216*h(y,1-y) = (108*y-71)^2 + 143")

# A short reproducible positive-eigenvalue certificate for the 25-vertex
# specimen: derive its polynomial again from the integer quotient.
w = [1,1,1,5,5,5,7]
E = [(0,1),(0,2),(1,2),(3,5),(4,5),(3,6),(4,6),(5,6)]
E += [(i,3+j) for i in range(3) for j in range(3) if i!=j]
A = s.zeros(7)
for i,j in E:
    A[i,j], A[j,i] = w[j], w[i]
p = s.Poly(A.charpoly().as_expr(), s.Symbol("lambda"))
assert p.gcd(p.diff()).degree() == 0
counts = [p.count_roots(*ab) for ab in [(0,s.oo),(1,2),(15,16)]]
assert counts == [3,2,1]
print("Positive roots: total, in (1,2), in (15,16):", counts)
print("s+ <", 2*2**2+16**2, "<", Q(2500,9))
```
