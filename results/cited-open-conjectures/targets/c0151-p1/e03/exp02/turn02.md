```python
import sympy as S
from itertools import product

k = S.symbols("k", positive=True)
d, h, z, y = S.symbols("d h z y")
s = k**3 + k**2
w = (k, k**2, k**3, k**3, k**2, S.Integer(1), s-1)
E = [(0,1),(1,2),(2,3),(3,4),(0,4)] + [(i,5) for i in range(1,5)] + [(i,6) for i in range(5)]
A = S.zeros(7)
for i,j in E:
    A[i,j] = A[j,i] = 1

# Exact maximum 3-cut: independent twins can be moved together to a best color.
# Check every cell coloring up to color permutations, uniformly for k = 2+d.
cost = {(i,j): S.Poly((w[i]*w[j]).subs(k,d+2), d) for i,j in E}
J = k**3
checked = 0
optimal = []
for c in product(range(3), repeat=7):
    if c[0] or any(c[i] > 1+max(c[:i]) for i in range(1,7)):
        continue
    excess = sum((cost[i,j] for i,j in E if c[i] == c[j]), S.Poly(0,d)) - S.Poly((d+2)**3,d)
    assert all(v >= 0 for v in excess.all_coeffs())
    if excess.is_zero:
        optimal.append(c)
    else:
        assert excess.eval(0) > 0
    checked += 1
print("cell partitions checked, minimizers:", checked, optimal)
n = sum(w)
for c in optimal:
    L = S.expand(sum(w[i]*w[j] for i in range(7) for j in range(i+1,7)
                     if c[i] != c[j] and not A[i,j]))
    print("J, L, limit Jn/L^(3/2):", J, L, S.limit(J*n/L**S.Rational(3,2), k, S.oo))

# h=1/k. Scale eigenvalues by k^3 to distinguish the Perron root and
# the four eigenvalues tending to zero. The other two tend to -1.
B = A*S.diag(h**2, h, 1, 1, h, h**3, 1+h-h**3)
P = S.Poly(B.charpoly(z).as_expr(), h)
p0,p1,p2 = (P.nth(i) for i in range(3))
print("limiting characteristic polynomial:", S.factor(p0))
at2 = lambda f: f.subs(z,2)
a = -at2(p1)/at2(S.diff(p0,z))
b = -at2(p2 + a*S.diff(p1,z) + a*a*S.diff(p0,z,2)/2)/at2(S.diff(p0,z))
print("Perron root through order h^2:", 2+a*h+b*h**2)

small = S.Poly(P.as_expr().subs(z,h*y), h)
assert all(small.nth(i) == 0 for i in range(4))
F = S.factor(small.nth(4))
print("limit of h^(-4) det(h*y*I-B):", F)
roots = S.roots(F,y)
assert sum(roots.values()) == 4
U2 = sum(v*r**2 for r,v in roots.items() if r > 0)
cap = (2+2*h+2*h**2/3)**2
gap = S.Poly(cap - (2+a*h+b*h**2)**2 - U2*h**2, h)
assert gap.nth(0) == gap.nth(1) == 0
print("limit of non-Perron positive energy / k^4:", U2)
print("limit of (4n^2/9-s^+)/k^4:", gap.nth(2))
print("limit of k^2(1-R):", gap.nth(2)/cap.subs(h,0))
```
