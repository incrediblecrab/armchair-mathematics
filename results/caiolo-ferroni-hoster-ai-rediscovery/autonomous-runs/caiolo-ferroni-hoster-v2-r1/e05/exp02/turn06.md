```python
import sympy as s

q, n, z, y = s.symbols("q n z y")
T = q**2 + q + 1                    # points in a plane
H = q*T + 1                         # points in a hyperplane
V = q*H + 1                         # points in PG(4,q)
planes = (q**2+1)*V                 # [5 choose 2]_q
through = (q**2+1)*T                # [4 choose 2]_q
assert s.expand(planes*T - V*through) == 0

def certify(label, expr):
    num, den = s.fraction(s.factor(expr))
    a, b = [s.Poly(v,q).shift(3) for v in (num,den)]
    print(label, "value at 3:", a.TC()/b.TC(),
          "min shifted numerator/denominator coeff:", min(a.all_coeffs()), min(b.all_coeffs()))
    assert min(a.all_coeffs()) >= 0 and b.TC() > 0 and min(b.all_coeffs()) >= 0
    return a.TC() > 0

g1, g2 = q*(q**2+1), q**2*(q+1)
M = q*(q+1)*(q**2+1-z)/T
# Choose the curvature to make the quadratic plane bound EXACT on both
# possible intersections with a fixed ambient hyperplane: a line or a full plane.
c = s.factor((M.subs(z,T) + g2 - 2*q**2)/((T-2)*(T-q-1)))
U = M - c*(z-2)*(z-q-1)
print("curvature:", c)
certify("curvature", c)
certify("empty plane slack", U.subs(z,0))
certify("singleton plane slack", U.subs(z,1)-q*(q+1)+(q+1)*g1/T)
# For 2<=z<=q+1, U>=M; collinear traces attain M.
# For a noncollinear triple at least 3q lines meet the trace.
certify("small spanning trace slack", M.subs(z,T)-2*q**2+3*q*g1/T)

# For z>=q+1, at least z(q+1)^2/(z+q) lines meet the trace (Cauchy),
# and at least z(z-1)/(q(q+1)) lines are spanned (pair counting).
# The resulting slack is concave in z: its quadratic term is nonpositive,
# and z/(z+q) is concave. It suffices to check both endpoints.
coef = (g2-g1)/(T*q*(q+1))
slack = U - 2*q**2 + g1/T*z*(q+1)**2/(z+q) + coef*z*(z-1)
certify("concavity", c-coef)
certify("large trace left endpoint", slack.subs(z,q+1))
assert s.factor(slack.subs(z,T)) == 0

# Every nonempty hyperplane trace gives gain >=2q relative to empty.
# For n>=H a random hyperplane has mean nH/V and variance <=mean.
# Thus at most V^2/(nH)<(q+1)^2 ambient hyperplanes are empty.
S1 = n*through
S2 = n*(n-1)*T
mom = S2-(q+2)*S1+2*(q+1)*planes
slope = q**2*(q**3-q**2-q-1)
base = -q*(q+1)+n*slope - planes*M.subs(z,0)-s.diff(M,z)*S1+c*mom
Dlo = base + 2*q*(V-(q+1)**2)
print("bound at hyperplane size:", s.factor(Dlo.subs(n,H)))
for i in range(3):
    term = s.factor((s.diff(Dlo,n,i)/s.factorial(i)).subs(n,H+1))
    print("coefficient of (n-H-1)^%d:"%i, term)
    assert certify("density certificate", term)

# Verify the unrelaxed bound is exactly zero on the rank-deficient
# benchmark X=a full hyperplane (represented with a formal extra top).
assert s.factor(base.subs(n,H) + 2*q*(V-1)+g2/q) == 0
print("Conclusion: for q>=3 and n>[4]_q, (q-1)B>2A+(q-1)^2 C.")
```
