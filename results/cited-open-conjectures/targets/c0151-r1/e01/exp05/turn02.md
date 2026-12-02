```python
import sympy as s

# Normalize squared quantities by (r-1)^2 and write v=z/r.
# For r>=3, k=r/(r-1)<=3/2. The two interlacing upper
# bounds become B+2*k^2*y*v and k*B+k^2*y*v, respectively.
x, y, v, d = s.symbols("x y v d", nonnegative=True)
S = x+y
Bmax = x**2+2*x*y
D1 = (S+v)**2-Bmax-s.Rational(9,2)*y*v
assert s.expand(D1-(y-v)**2-2*v*(x-y/4)) == 0
print("If 4x>=y: normalized apex-deletion slack >= (y-v)^2+2v(x-y/4)")

room = s.factor((9*y**2/16-Bmax).subs(y,4*x+d))
assert s.expand(room-d*(9*d+40*x)/16) == 0
D2 = (y+v)**2-s.Rational(3,2)*9*y**2/16-s.Rational(9,4)*y*v
assert s.expand(D2-(v-y/8)**2-9*y**2/64) == 0
print("If y=4x+d: 9y^2/16-Bmax =",room)
print("Normalized bipartite-deletion slack >= (v-y/8)^2+9y^2/64")

# Does failure at r=3 come only from using Ando-Lin on the core?
# Choose y=10x, z=30x, where x is the sum of all earlier cell sizes.
r, h, Y, Z = 3, 2, 10*x, 30*x
n = r*(x+Y)+Z
e = r*Y*Z
target = (h*n/r)**2
U2max = r*h*Bmax.subs(y,Y)+e
print("r=3 obstruction: n, target, 2e, bipartite upper bound =",
      tuple(s.expand(q) for q in (n,target,2*e,U2max)))
assert s.expand(2*e-target) == 36*x**2

# Shortest-row deletion uses only edge counts, not completeness of
# the consecutive joins. Compute the slack for a cycle of length L.
L, t, X = s.symbols("L t X", positive=True)
m_upper = L*t**2+2*t*X+X**2/4
deleted_upper = 2*t**2+t*X
slack = s.expand((L*t+X)**2/4-m_upper-deleted_upper)
print("Cycle-row slack coefficients of tX, t^2:",
      s.factor(slack.coeff(X)/t),s.factor(slack.subs(X,0)/t**2))
print("At length 7:",s.factor(slack.subs(L,7)))
```
