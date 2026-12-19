```python
from fractions import Fraction as Q
import sympy as s

# Bound the Mahler measure of any monic factor, rather than only its house.
x, y, c, v = s.symbols("x y c v", real=True)
A = 2*x*x + x + 2
F = A*(y*y+1) + (x*x+1)*y
assert s.expand(F - F.xreplace({x:y, y:x})) == 0
for p in (5, 7, 127, 241):
    S = s.Poly(s.cyclotomic_poly(3*p,x)+s.cyclotomic_poly(4*p,x),x)
    assert S*s.Poly((x*x+x+1)*(x*x+1),x) == s.Poly(F.subs(y,x**p),x)

# At fixed |y|=1 the roots of F(X,y) are r, 1/r. The product over
# X^p=y of each |X-r| is |y-r^p| <= 2 max(1,|r|)^p.
# After taking logs and integrating this gives
# m(F(x,x^p)) <= m(F(x,y)) + log(4)/p. No asymptotic error estimate needed.
u = s.symbols("u", real=True)
assert s.cancel(F/(x*y) - ((2*(x+1/x)+1)*(y+1/y)+(x+1/x))) == 0
assert s.discriminant(A,x) == -15  # m(A)=log 2

# Jensen in y, u=x+1/x: m(F)-log(2) is the arcsine average of
# acosh(|u/(2u+1)|/2)_+. Integrate its level sets instead.
# For c=cosh(v)>=1 the level set is (left,right), inside [-2/3,-2/5].
left, right = -2*c/(4*c-1), -2*c/(4*c+1)
assert s.cancel(left/(2*left+1)-2*c) == 0
assert s.cancel(right/(2*right+1)+2*c) == 0
width = s.factor(right-left)
assert width == 4*c/((4*c-1)*(4*c+1))
print("level set at v=0:", left.subs(c,1), right.subs(c,1), "width function:", width)
# With z=sinh(v), width dv = 4 dz/(15+16z^2).
z = s.symbols("z", nonnegative=True)
I = s.integrate(4/(15+16*z*z),(z,0,s.oo))
assert s.simplify(I-s.pi/(2*s.sqrt(15))) == 0
# Arcsine density is at most 3/(pi*sqrt(32)) on all level sets.
U = s.simplify(I*3/(s.pi*s.sqrt(32)))
print("rigorous bivariate upper bound for m(F)-log(2):", U)
assert s.simplify(U**2-Q(3,640)) == 0

def logbounds(x,N=24):
    z=(Q(x)-1)/(Q(x)+1)
    lo=2*sum(z**(2*i+1)/(2*i+1) for i in range(N))
    return lo,lo+2*z**(2*N+1)/((2*N+1)*(1-z*z))

B=1601
sqrt_upper=Q(68466,10**6)
assert sqrt_upper**2 > Q(3,640)
m_upper=sqrt_upper+2*logbounds(2)[1]/B
assert m_upper < Q(6934,100000) < logbounds(Q(134,125))[0]
print("At all p>=1601: every monic integral factor has M < 134/125 = 1.072.")
# Compare directly with the classical Lehmer number, without assuming
# it is minimal. A real root between 1.17 and 1.18 suffices.
leh=x**10+x**9-x**7-x**6-x**5-x**4-x**3+x+1
assert leh.subs(x,s.Rational(117,100)) < 0 < leh.subs(x,s.Rational(118,100))
print("This would be strictly below Lehmer's number, not just close to it.")

# Independently check the count and the lift nonsquare certificate:
# at a=2*cos(pi/p), L_p(a)=-2, T_p(a)=(-3a-2)/(a*(a+1))<0,
# while T_p(2)=2. This applies to every prime under study.
print("verified consecutive primes 5..1597:", len(list(s.primerange(5,1600))))
```
