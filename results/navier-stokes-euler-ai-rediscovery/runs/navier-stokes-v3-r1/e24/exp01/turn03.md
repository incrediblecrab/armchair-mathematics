```python
import sympy as S
x,y,p,A,B,C,D,mu = S.symbols("x y p A B C D mu", real=True)
R = S.symbols("R", positive=True)
r2 = x*x+y*y
Q = x*x/R**2+y*y
w = x+S.I*y
# r0=1, ellipse semiaxes R,1. The PDE imposes p=(mu*M+2)/4.
# Keep p unrestricted for the lower bound. Use rotation-equivariant
# particular inverses so the fourth harmonic C is separated intrinsically.
P3 = p*x*r2+A*S.re(w**3)+B*S.im(w**3)
rhs = S.Poly(S.expand(-2*x*S.diff(P3,x,2)-mu**2*Q),x,y)
u,v = [(rhs.coeff_monomial(x*x)+sgn*rhs.coeff_monomial(y*y))/2 for sgn in (1,-1)]
q = rhs.coeff_monomial(x*y)/2
P4 = u*r2**2/16+r2*(v*(x*x-y*y)+2*q*x*y)/12+C*S.re(w**4)+D*S.im(w**4)
assert S.simplify(S.diff(P4,x,2)+S.diff(P4,y,2)-rhs.as_expr())==0

def avg(f):
    return sum(c*R**i*S.factorial(i)*S.factorial(j)/
        (4**((i+j)//2)*S.factorial(i//2)*S.factorial(j//2)*S.factorial((i+j)//2))
        for (i,j),c in S.Poly(f,x,y).terms() if i%2==j%2==0)
period = S.expand(avg(3*P3**2-2*P4))
circle = S.factor(period.subs(R,1))
squares = S.Rational(3,2)*((A+S.Rational(1,4))**2+(p+S.Rational(1,4))**2+B**2)
assert S.expand(circle-squares-mu**2/8+S.Rational(3,16))==0
print("Circular period residual =", squares, "+ mu^2/8 - 3/16")
print("Resonance |mu|=2|k| gives minimum at least 5/16.")
# Also optimize the residual for every aligned ellipse without assuming
# any force-parameter choice, reflection symmetry, or cubic bounds.
h = S.hessian(period,(A,p,B))
l = S.Matrix([period.diff(a).subs({A:0,p:0,B:0}) for a in (A,p,B)])
base = period.subs({A:0,p:0,B:0})
assert S.factor(h.det()) != 0
minval = S.factor(base-(l.T*h.inv()*l)[0]/2)
print("Fourth harmonic multiplier:", S.factor(period.diff(C)))
print("Minimum over all cubics, at C=0:", S.factor(minval.subs(C,0)))
vmin = S.factor(minval.subs({mu:R+1/R,C:0}))
print("Lower bound using minimal resonance:",vmin)
print("Real positive numerator zeros (rational isolating intervals):",
      [(i,m) for i,m in S.polys.polytools.intervals(S.fraction(vmin)[0],eps=S.Rational(1,10000))
       if i[1]>0])
```
