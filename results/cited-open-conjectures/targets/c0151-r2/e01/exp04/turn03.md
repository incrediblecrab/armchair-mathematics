```python
import sympy as s
from itertools import combinations

Q, F = s.Rational, s.factor
r = s.symbols("r", positive=True)
y, z = s.symbols("y z", nonnegative=True)
g = (r-1)/r
T = g*(1-1/r**2)

# A matching of label pairs deletes 2*floor(r/2) ordered joins.
# The weaker loss (r-1)*y^2/r^2 works for both parities.
D = g*(1-z)**2 - g*y**2/r + 2*y*z
cap = r**2/(r**2+2*r-1)
assert F(cap-D.subs(z,1-y)-(y-cap)**2/cap) == 0
assert F(T-D.subs({z:0,y:g**2})-g/r**2*(r*g**4-1)) == 0
assert F((T-cap)*r**3*(r**2+2*r-1)-(r**3*(r-4)+3*r-1)) == 0
print("Paired r>=4, either parity: r*g^4 starts at", (r*g**4).subs(r,4),
      "; second endpoint gap numerator = r^3*(r-4)+3*r-1", flush=True)

# The unmatched r=3 variant: last-layer graph K_{2yn/3,yn/3}.
# Compare the last layer to its complement, whose hub is isolated internally.
g, q, x = Q(2,3), Q(17,36), 1-y-z
assert q*q-Q(2,9) == Q(1,1296) and q<g
H = (g-g*x)*(g-q*y)-y*(g*x+z)
assert F(54*H-(y*(19*y-12)+(24-35*y)*z)) == 0
assert F(54*H.subs(z,Q(1,5))-19*(y-Q(1,2))**2) == Q(1,20)
assert F(54*H.subs(z,1-y)-54*(y-Q(71,108))**2) == Q(143,216)
print("54*last-cut determinant =", s.expand(54*H),
      "; minima on z=1/5 and z=1-y:", Q(1,20), Q(143,216), flush=True)

# Leftover strip: 4/9 <= y <= 12/19 and 0 <= z <= 1/5.
# Use the actual missing paired joins in the hub-deleted Ando-Lin bound.
a2 = g**2*(1-z)**2-Q(4,27)*y**2
K = (g-y*z/g)**2-a2
assert F(s.diff(K,z)+2*(y-g**2)*(1-z*(1+y/g**2))) == 0
assert Q(1,5)*(1+Q(12,19)/g**2) < 1
k = K.subs(z,Q(1,5))
assert s.diff(k,y,2)>0 and s.diff(k,y).subs(y,Q(12,19))<0
assert k.subs(y,Q(12,19)) == Q(64,27075)
print("Minimum refined squared margin on leftover strip:", Q(64,27075), flush=True)

# Direct adjacency certificate for an interior graph that defeats the
# one-shot r=3 density cutoff. Cell blow-ups add only zero eigenvalues.
w = [1,1,1,5,5,5,7]
E = {(0,1),(0,2),(1,2),(3,5),(4,5),(3,6),(4,6),(5,6)}
E.update((i,3+j) for i in range(3) for j in range(3) if i!=j)
M = s.zeros(7)
for i,j in E:
    M[i,j], M[j,i] = w[j], w[i]
n, m = sum(w), sum(w[i]*w[j] for i,j in E)
omega = max(k for k in range(1,8) if any(
    all(e in E for e in combinations(c,2)) for c in combinations(range(7),k)))
p = M.charpoly().as_poly()
L = U = 0
for (lo,hi), mult in p.intervals(eps=Q(1,10**6)):
    if hi>0:
        assert lo>=0
        L += mult*lo**2
        U += mult*hi**2
L,U = s.floor(100*L)/100, s.ceiling(100*U)/100
rhs = (n*(1-Q(1,omega)))**2
assert Q(2*m,n**2)>Q(16,27) and U<rhs
print("n,m,omega =", (n,m,omega), "; density =", Q(2*m,n**2))
print("Quotient characteristic polynomial:", F(p.as_expr()))
print("Certified s+ interval:", (L,U), "; squared RHS =", rhs)
```
