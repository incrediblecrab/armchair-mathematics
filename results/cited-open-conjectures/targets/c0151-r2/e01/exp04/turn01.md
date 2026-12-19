```python
import sympy as s
import networkx as nx
from itertools import combinations

r = s.symbols("r", positive=True)
y, z, t = s.symbols("y z t", nonnegative=True)
g = (r-1)/r
T = g*(1-1/r**2)
x = 1-y-z
F = s.factor
assert F(T*r/(r+1) - g**2) == 0

# For the small-y case, the two-block matrix has nonpositive smaller eigenvalue.
B = s.Matrix([[g*(1-z), s.sqrt(y*z)], [s.sqrt(y*z), 0]])
assert F((g*s.eye(2)-B).det() - z*(g**2-y)) == 0
print("Small-y determinant at g:", F((g*s.eye(2)-B).det()))

for name, D, cap, peak, rmin in [
    ("ordinary", g*x**2+2*y*(g*x+z), s.Rational(1,2), s.Rational(1,2), 3),
    ("paired", g*(1-z)**2-y**2/r+2*z*y, r/(r+2), r/(r+2), 4),
]:
    a, b = D.subs(z, 0), D.subs(z, 1-y)
    chord = a + z*(b-a)/(1-y)
    assert F(chord-D-g*z*x) == 0
    assert F(cap-b-(y-peak)**2/cap) == 0
    print(name, "endpoints:", F(a), F(b), "; second endpoint cap:", cap)
    # First endpoint decreases in y. Check both cap gaps for EVERY r >= rmin.
    assert F(-s.diff(a,y)/(2*y)) in (g, 1/r) or F(-s.diff(a,y)/(2*y)-g) == 0
    for label, gap in [("first", T-a.subs(y,g**2)), ("second", T-cap)]:
        num, den = s.cancel(gap.subs(r,t+rmin)).as_numer_denom()
        for p in (num, den):
            assert all(c >= 0 for c in s.Poly(p,t).all_coeffs()) and p.subs(t,0)>0
        print(" ", label, "gap at r =", rmin, ":", F(gap.subs(r,rmin)),
              "; numerator for r=t+"+str(rmin)+":", s.expand(num))

print("Paired r=3 endpoint diagnostic, T-D at y=3/5,z=2/5:",
      F((T-(g*(1-z)**2-y**2/r+2*z*y)).subs(
          {r:3, y:s.Rational(3,5), z:s.Rational(2,5)})))
d = s.symbols("d")  # d = 2m/n²; triangle-freeness gives s- >= lambda_1² >= n²d²
print("Triangle-free squared-bound margin from d-d²:", F(s.Rational(1,4)-d+d**2))

# Independent check from the adjacency definition on actual balanced blow-ups.
# Each (layer,label) cell is independent; every specified join is complete.
# Nonzero eigenvalues are those of A_template * diag(cell sizes).
def specimen(r, sizes, hub, paired):
    last = len(sizes)-1
    cells = [(k,i) for k in range(last+1) for i in range(r)]
    H = nx.Graph()
    H.add_nodes_from(range(len(cells)+1))
    w = [sizes[k] for k,i in cells]+[hub]
    for u,v in combinations(range(len(cells)),2):
        k,i = cells[u]
        l,j = cells[v]
        if (k==l==0 or (l==k+1 and i!=j)
                or (paired and k==l==last and i//2!=j//2)):
            H.add_edge(u,v)
    for u,(k,i) in enumerate(cells):
        if k==last:
            H.add_edge(u,len(cells))
    n = sum(w)
    omega = max(map(len,nx.find_cliques(H)))
    Q = s.zeros(len(w))
    for u,v in H.edges:
        Q[u,v], Q[v,u] = w[v], w[u]
    p = Q.charpoly().as_poly()
    upper = 0
    for (lo,hi), mult in p.intervals(eps=s.Rational(1,10**6)):
        if hi>0:
            assert lo>=0
            upper += mult*hi**2
    upper = s.ceiling(100*upper)/100
    target = (n*(1-s.Rational(1,omega)))**2
    assert upper <= target
    print(("paired" if paired else "ordinary"), (r,sizes,hub),
          "n,omega =", (n,omega), "quotient polynomial =", F(p.as_expr()),
          "; certified s+ <=", upper, "; squared RHS =", target)

specimen(2,[1,1],1,False)
specimen(3,[1,1,3],1,False)
specimen(4,[1,1],1,True)
specimen(4,[1,3],1,True)
```
