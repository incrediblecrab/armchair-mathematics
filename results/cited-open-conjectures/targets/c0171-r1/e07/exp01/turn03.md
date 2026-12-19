```python
import sympy as S

Q = S.Rational
t = S.sqrt(2)/2

# Root budget, multiplied by sqrt(k+ell). Set x=sqrt(ell+1),
# x+p=sqrt(k+ell), so k-1=2*x*p+p**2.
x, p = S.symbols("x p", positive=True)
ell = x*x-1
root_slack = (2*x*p+p*p)/2 - (ell+t)*p/x
assert S.simplify(root_slack-p*(p/2+(1-t)/x)) == 0
print("root-budget slack:", p*(p/2+(1-t)/x))

# Dropping a degree-at-most-four off-geodesic vertex: a=sqrt(d_u),
# b=sqrt(d_u-1). The total surviving gain charged to u is at most
# b**2*(1/b-1/a)=b/[a*(a+b)], using (a-b)*(a+b)=1.
a, b = S.symbols("a b", positive=True)
print("half lost factor minus maximum gain:",
      S.factor(1/(2*a)-b/(a*(a+b))))

# A single induction in place of four bootstrap steps and a tail.
# At radius j=2+2*n the proposed normalized degree floor is d(n).
# The next radius is always truncated to h when taking the actual ball.
n = S.symbols("n", nonnegative=True, integer=True)
j = 2+2*n
d = n*n+10*n+18
dn = d.subs(n,n+1)
alpha = j+Q(11,4)
beta = Q(9,20)+Q(11,10)/d
u = n+6
upper = u-7/(2*u)
assert S.expand(dn-u*u+7) == 0
assert S.factor(upper**2-dn) == 49/(4*u**2)
den = 40*d*u*(8*n+19)
poly = S.Poly(S.cancel(den*(d/alpha-1-beta*upper)),n)
assert all(c>0 for c in poly.all_coeffs())
print("base floor:", d.subs(n,0))
print("next floor:", S.expand(dn), "; positive sqrt upper bound:", upper)
print("sqrt majorant squared slack:", S.factor(upper**2-dn))
print("one-step positive numerator:", poly.as_expr())
print("one-step positive denominator:", den)
print("normalized floors at j=2,4,6,8,10,12:",
      [d.subs(n,i) for i in range(6)])
```
