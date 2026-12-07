```python
import sympy as s

# Parameterize the entire second-leaf branch by m = 1/(3*(t-1)).
m, z, r = s.symbols("m z r", real=True)
k = 1/(1+2*m)
c = m*k
u, v = 1+z, 1-3*z
L = v+k*u+c
h = s.Matrix([s.Rational(1,2), -s.Rational(1,2)])
y = s.Matrix([-3*m/2, c/2])
g = s.Matrix([-m, 0])
w = s.Matrix([u, v])
X = [w, h, g, y]
f = s.factor
def zero(a):
    assert f(a) == 0, f(a)

# Use one short-side endpoint at a time. h,y,g are collinear,
# and g is the fixed horizontal-axis crossing. Raw mass at w is 1.
py = 4*v*(2*u-1)/(m*(3-k))
p = [1, 2*v+c*py, 12*z**2/m, py]
J = {(0,1):2*k*(2*u+3*m)*v/L,
     (0,2):12*k*z**2/L,
     (1,2):24*k*v*z**2/L,
     (1,3):3*m*py/(3*m+1)}
N = f(sum(p))
zero(N-L/c)
for i in range(4):
    load = s.zeros(2,1)
    for (a,b),j in J.items():
        if i==a: load += j*(X[a]-X[b])
        if i==b: load += j*(X[b]-X[a])
    for err in load-p[i]*s.diag(1,3)*X[i]: zero(err)

for j in range(2):
    zero(sum(p[i]*X[i][j] for i in range(4)))
zero(sum(p[i]*X[i][0]*X[i][1] for i in range(4)))
A,B = [f(sum(p[i]*X[i][j]**2 for i in range(4))/N) for j in range(2)]
zero(A-m*u)
zero(B-c*v)
print("normalized endpoint moments:",A,B)
print("equal mixture:",f((A+A.subs(z,-z))/2),f((B+B.subs(z,-z))/2))
print("normalizer",N)

# Independently check the signs over both signs of z without sampling:
# z=(q-1)/(4(q+1)) covers (-1/4,1/4); factor out the possible z^2 zero.
q = s.symbols("q", positive=True)
def positive(expr):
    a,b = s.fraction(s.cancel(s.sympify(expr).subs(z,(q-1)/(4*(q+1)))))
    for poly in (a,b):
        assert all(i>0 for i in s.Poly(poly,q,m).coeffs()), poly
for expr in (N,p[1],p[2]/z**2,p[3],J[0,1],J[0,2]/z**2,
             J[1,2]/z**2,J[1,3],L):
    positive(expr)

# Reset interpolation for every 1<r<=3.
theta = (r-1)/2
for i in range(4):
    load = s.zeros(2,1)
    for j in range(4):
        if j==i: continue
        old = J.get(tuple(sorted((i,j))),0)
        load += (theta*old+(1-theta)*p[i]*p[j]/N)*(X[i]-X[j])
    for err in load-p[i]*s.diag(1,r)*X[i]: zero(err)

# Global upper bound from opposite side slacks, including after scaling.
U,V = s.symbols("U V")
gap = s.Poly((4-3*U-V)*(V+k*U+c),U,V)
for monomial,val in [((0,0),4*c),((2,0),-3*k),((0,2),-1)]:
    zero(gap.coeff_monomial(monomial)-val)
for pt in (h,y,g):
    zero(pt[1]+k*pt[0]+c)
    positive(4-3*pt[0]-pt[1])
zero(4-3*u-v)
print("global support: 3*k*A+B <= 4*c, endpoint designs tight")
for d in (s.Rational(1,8),s.Rational(1,16),s.Rational(1,32)):
    print("delta",d,"endpoint dictionary moment pairs",
          [tuple(f(a.subs({z:sg*d,m:s.Rational(2,3)})) for a in (A,B)) for sg in (1,-1)])
print("All symbolic balances, signs, and moments passed.")
```
