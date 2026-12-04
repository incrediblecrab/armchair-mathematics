```python
import sympy as s
from sympy.polys.matrices import DomainMatrix
x,y=s.symbols('x y')
I=s.I
def mon(k):
    return [(m-j,j) for m in range(k+1) for j in range(m+1)]
def coeff(p,k):
    p=s.Poly(p,x,y)
    return [p.coeff_monomial(e) for e in mon(k)]
def jet(p,k):
    return sum(c*x**i*y**j for (i,j),c in zip(mon(k),coeff(p,k)))
def solve(M,r):
    R,piv=DomainMatrix.from_Matrix(M.row_join(r)).to_field().rref()
    assert M.cols not in piv
    R=R.to_Matrix()
    z=s.zeros(M.cols,1)
    for i,j in enumerate(piv): z[j]=R[i,-1]
    assert M*z==r
    return z,len(piv)
# Real quartic completion from level curves
# (x - (25/3)y^2 - c(h))^2/4 + y^2 = h,  c'(0)=-4/3.
h2=x*x/4+y*y
q=s.Rational(25,3)*y*y-s.Rational(4,3)*h2
h3=-x*q/2
h4=q*q/4+s.Rational(2,3)*x*h3
h=s.expand(h2+h3+h4)
J=1-2*x+4*x**2-8*x**3
X,Y=-s.diff(h,y),s.diff(h,x)
O=jet((1-5*h)*J-s.Rational(1,2),3)
def L(p,n):
    return X*s.diff(p,x)+Y*s.diff(p,y)+n*I*O*p
def polys(k):
    return [x**i*y**j for i,j in mon(k)]
def mat(columns):
    return s.Matrix(columns).T
# Fix a normalized primary Bernoulli jet before coupling the two tests.
T=mat([coeff(L(p,2),3)+[s.Poly(p,x,y).coeff_monomial(x)] for p in polys(3)])
Bv,_=solve(T,s.Matrix([0]*10+[1]))
B=s.expand(sum(z*p for z,p in zip(Bv,polys(3))))
print("h4 =",s.expand(h4),"\nB through cubic =",B)
# Unknowns: the primary a,b,d through 4, its Bernoulli quartic,
# and the forced mode-four scalar C through 2, with L4 C = -W.grad B.
U=[(f,p) for f in ('a','b','d') for p in polys(4)]
U += [('P',p) for p in polys(4)[10:]]+[('C',p) for p in polys(2)]
def residual(a,b,d,P,C):
    Zx=2*I*b-s.diff(d,y)+5*a
    Zt=J*s.diff(a,y)-s.diff(b,x)+5*d*J
    Zy=s.diff(d,x)-2*I*a*J+5*b
    eq=[O*Zy-Y*Zt-s.diff(P,x),Y*Zx-X*Zy-2*I*P,
        X*Zt-O*Zx-s.diff(P,y),s.diff(a,x)+s.diff(b,y)+2*I*d*J]
    return sum((coeff(e,3) for e in eq),[])+coeff(
        L(C,4)+a*s.diff(B,x)+b*s.diff(B,y)+2*I*d*J*B,2)+[
        s.sympify(a).subs({x:0,y:0}),s.sympify(b).subs({x:0,y:0})]
M=mat([residual(*(p if f==g else 0 for g in ('a','b','d','P','C'))) for f,p in U])
for sign in [1,-1]:
    rhs=-s.Matrix(residual(0,0,0,B,0))
    rhs[-2]=sign
    z,rk=solve(M,rhs)
    print("a(0) =",sign,"b(0)=0, beta=1; signed torque =", -sign,
          "joint rank =",rk,"of",M.shape,
          "four-mode scalar =",s.expand(sum(w*p for w,(f,p) in zip(z,U) if f=='C')))
```
