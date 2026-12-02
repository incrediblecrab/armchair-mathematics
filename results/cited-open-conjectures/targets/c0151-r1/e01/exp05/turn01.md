```python
import sympy as s

r, a, b, y, z = s.symbols("r a b y z", positive=True)
h = r - 1
Q = h**2*y**2 - 2*(2*r-1)*y*z/r + (h*z/r)**2
square = (h*y - h*z/r)**2
assert s.simplify(Q - square - 2*(r*(r-4)+2)*y*z/r) == 0
print("Q minus square =", s.factor(Q-square))
print("Q at r=3, z=3y:", s.factor(Q.subs({r:3, z:3*y})))

for layers, example in [
    ([a,y], {r:3,a:1,y:5,z:15}),
    ([a,b,y], {r:3,a:1,b:1,y:13,z:39}),
]:
    S = sum(layers)
    x = S-y
    n = r*S+z
    # In each indexed layer there are r cells. Distinct indices are
    # joined within the base and across consecutive layers.
    B = a*a + 2*sum(u*v for u,v in zip(layers,layers[1:]))
    mF = r*h*B/2
    e = r*y*z
    target = (n*h/r)**2
    U1 = 2*h*mF/r + 2*e  # delete apex; color by index
    U2 = 2*mF + e        # retain apex and last layer: complete bipartite
    rem = s.expand(S**2-y**2-B)
    assert s.simplify(target-U1-Q-h**2*rem-2*h**2*x*z/r) == 0
    assert s.expand(x**2+2*x*y-B-rem) == 0
    print("layers:", layers, "nonnegative remainder:", rem)
    print("example n, mF, e, target, U1, U2:",
          tuple(v.subs(example) for v in (n,mF,e,target,U1,U2)))

# At r=3 the first certificate suffices when 4x >= y; use the
# second when 4x <= y, where x is the sum of earlier layer sizes.
x, d = s.symbols("x d", nonnegative=True)
assert s.expand(Q.subs(r,3)+8*x*z/3
                - (2*y-2*z/3)**2 - 2*z*(4*x-y)/3) == 0
edge_room = 27*y**2/8 - 6*(x**2+2*x*y)
print("r=3 second certificate, edge room at y=4x+d:",
      s.factor(edge_room.subs(y,4*x+d)))
lower = 4*(y+z/3)**2 - 3*y*z - 27*y**2/8
assert s.expand(lower - (2*z/3-y/4)**2 - 9*y**2/16) == 0
print("r=3 second certificate slack >= (2z/3-y/4)^2 + 9y^2/16")

L = s.Symbol("L")
def cycle_poly(k):
    A = s.Matrix(k,k,lambda i,j: int((i-j)%k in (1,k-1)))
    return s.factor(A.charpoly(L).as_expr())

print("C5 characteristic polynomial:", cycle_poly(5))
u,v,w,c = s.symbols("u v w c")
P = u+v+w
D = P-c  # negative eigenvalues are -c and -D
gap = (c**2+D**2-u**2-v**2-w**2)/2  # m-s+
tr3 = u**3+v**3+w**3-c**3-D**3
assert s.expand(P*gap-u*v*w+tr3/3) == 0
print("C5 trace certificate: (u+v+w)(m-s+) = uvw - tr(A^3)/3")

t,X = s.symbols("t X", nonnegative=True)
# Delete a shortest C7 row. m <= 7t^2+2tX+X^2/4 by residual Mantel;
# the deleted edges number at most 2t^2+tX.
print("C7 row-subgraph slack >=", s.expand(
    (7*t+X)**2/4 - (7*t**2+2*t*X+X**2/4) - (2*t**2+t*X)))
print("C7 characteristic polynomial:", cycle_poly(7))
f = L**3+L**2-2*L-1
lo,hi = s.Rational(16,13),s.Rational(5,4)
print("C7 cubic endpoint signs:", f.subs(L,lo), f.subs(L,hi))
print("C7 s+ > 4+2*(16/13)^2 =", 4+2*lo**2,
      "; deletion upper bound = 9; squared target = 49/4")
```
