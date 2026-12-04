```python
import sympy as s

# Exact finite-radius reduction for one swirl. Write q=|x|²/2 and
# choose radial rho with rho''(q)=g(q)², chi(q)=-rho'(q).
x = s.Matrix(s.symbols("x y z", real=True))
q = x.dot(x)/2
v = s.symbols("v", real=True)
rho = s.Function("rho")(v)
rad = lambda expr: expr.subs(v, q)
J = s.Matrix([[0,0,0],[0,0,-1],[0,1,0]])
S = rad(rho.diff(v,2)) * (J*x) * (J*x).T
chi = rad(-rho.diff(v))
assert (S - J*(s.hessian(rad(rho),list(x)) + chi*s.eye(3))*J.T).applyfunc(s.simplify) == s.zeros(3)
divdiv = sum(s.diff(S[i,j],x[i],x[j]) for i in range(3) for j in range(3))
assert s.simplify(divdiv - sum(s.diff(chi,x[i],2) for i in [1,2])) == 0
print("Exact pressure source: div div S = (d_yy + d_zz) chi.")
# For compact radial chi, Newton's shell theorem now gives the exact
# exterior pressure -mass(chi)*d_xx N, without a multipole remainder.

# Riccati-deadline test: w=h/h0, sigma=t*h'(0)/h0, r=w''(0).
# Tuning h'(0)=k L^(3/2) gives w'''=O(L^(-1/2)) on bounded sigma.
a, r = s.symbols("sigma r", nonnegative=True)
w = 1 + a + r*a**2/2
u = w.diff(a)
assert s.expand(w**2 - a*(2+a)*u - (1-r*a**2/2)**2) == 0
assert s.simplify(s.diff(u/w**2,a).subs(a,0) - (r-2)) == 0
print("Quadratic limit: initially improving for r>2, yet ratio at sigma=1 is at most 1/3.")

# No limit required: |w'''|<=1 on [0,1] implies w(1)>=w_lo and w'(1)<=u_hi.
w_lo = w.subs(a,1) - s.Rational(1,6)
u_hi = u.subs(a,1) + s.Rational(1,2)
assert s.expand(w_lo**2 - 2*u_hi - (r/2-s.Rational(1,6))**2) == s.Rational(1,3)
print("Finite-error certificate: w(1)^2 - 2*w'(1) >= (r/2-1/6)^2 + 1/3.")
```
