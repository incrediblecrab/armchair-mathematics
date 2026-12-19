```python
import sympy as s
import networkx as nx
from itertools import combinations

F, Q = s.factor, s.Rational
r, y, z = s.symbols("r y z", positive=True)
g, x = (r-1)/r, 1-y-z
T = g*(1-1/r**2)

# A matching of floor(r/2) label pairs removes 2*floor(r/2)
# ordered label joins in the last layer. This also handles one unmatched label.
# Its density loss relative to the complete r-partite layer is >= (g/r)*y**2.
for k in range(2, 10):
    lost = 2*sum(i//2 == j//2 for i,j in combinations(range(k), 2))
    assert lost == 2*(k//2) and lost >= k-1
D = g*(1-z)**2-(g/r)*y**2+2*y*z
cap = r**2/(r**2+2*r-1)
assert F(cap-D.subs(z,1-y)-(y-cap)**2/cap) == 0
assert F(T-D.subs({z:0,y:g**2}) - g/r**2*(r*g**4-1)) == 0
assert F((T-cap)*r**3*(r**2+2*r-1) - (r**3*(r-4)+3*r-1)) == 0
print("Paired, allowing one unmatched label: r*g^4 at r=4 =",
      (r*g**4).subs(r,4), "; cap gap at r=4 =", F((T-cap).subs(r,4)))

# r=3: the same two-block test can use the entire last layer as one block.
# Write a,b for the normalized positive-part Frobenius norm bounds of
# the two diagonal blocks, c for the Frobenius norm of the off-diagonal block.
# If a+b <= g and (g-a)(g-b) >= c^2, the comparison passes.
g = Q(2,3)
q = Q(17,36)  # upper bound on sqrt(2)/3 for the complete bipartite last layer
assert q*q >= Q(2,9) and q < g
H = (g-g*x)*(g-q*y)-y*(g*x+z)
assert s.diff(H,z,2) == 0
assert F(H.subs(z,0)-Q(19,54)*y*(y-Q(12,19))) == 0
print("Last-layer cut: determinant margin at z=0:", F(H.subs(z,0)))
for endpoint in (Q(1,5), 1-y):
    pol = s.Poly(H.subs(z,endpoint),y)
    a,b,c = pol.all_coeffs()
    minimum = F(c-b*b/(4*a))
    assert a > 0 and minimum > 0
    print("  z =", endpoint, "; exact unconstrained minimum in y =", minimum)

# Remaining strip: 4/9 <= y <= 12/19, z <= 1/5.
# For the hub cut use Ando-Lin on the actual hub-deleted edge density.
# a_core^2 <= g^2*(1-z)^2 - 4*y^2/27. Squaring is safe since yz <= 1/4 < g^2.
K = (g-y*z/g)**2 - (g**2*(1-z)**2-Q(4,27)*y**2)
assert F(s.diff(K,z)+2*(y-g**2)*(1-z*(1+y/g**2))) == 0
assert Q(1,5)*(1+Q(12,19)/g**2) < 1
pol = K.subs(z,Q(1,5))
assert s.diff(pol,y,2)>0 and s.diff(pol,y).subs(y,Q(12,19))<0
minimum = F(pol.subs(y,Q(12,19)))
assert minimum > 0
print("Hub cut: exact squared margin lower bound on remaining strip =", minimum)

# Explicit interior specimen where the unrefined density test fails for odd r=3.
# Vertices 0..2 are the K3, 3..5 are shadows, 6 is the hub (before blow-up).
H0 = nx.complete_graph(3)
H0.add_edges_from((i,3+j) for i in range(3) for j in range(3) if i!=j)
H0.add_edges_from([(3,5),(4,5),(3,6),(4,6),(5,6)])
w = [1,1,1,5,5,5,7]
M = s.zeros(7)
m = 0
for i,j in H0.edges:
    M[i,j], M[j,i] = w[j], w[i]
    m += w[i]*w[j]
n = sum(w)
omega = max(map(len,nx.find_cliques(H0)))
p = M.charpoly().as_poly()
lo_sum = hi_sum = 0
for (lo,hi), mult in p.intervals(eps=Q(1,10**8)):
    if hi>0:
        assert lo>=0
        lo_sum += mult*lo**2
        hi_sum += mult*hi**2
L,U = s.floor(100*lo_sum)/100,s.ceiling(100*hi_sum)/100
assert Q(2*m,n*n) > Q(16,27) and U < (n*(1-Q(1,omega)))**2
print("n, m, omega =", (n,m,omega), "; density =", Q(2*m,n*n))
print("Quotient characteristic polynomial:", F(p.as_expr()))
print("Certified s+ interval:", (L,U), "; squared RHS =", (n*(1-Q(1,omega)))**2)
```
