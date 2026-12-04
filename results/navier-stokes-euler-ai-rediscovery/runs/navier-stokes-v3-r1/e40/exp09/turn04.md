```python
import sympy as s
from sympy.polys.matrices import DomainMatrix
x,y=s.symbols('x y')
I=s.I
def exps(k):
    return [(m-j,j) for m in range(k+1) for j in range(m+1)]
def basis(k):
    return [x**i*y**j for i,j in exps(k)]
def coeff(p,k):
    d=s.Poly(p,x,y).as_dict()
    return [d.get(e,0) for e in exps(k)]
def jet(p,k):
    return sum(c*q for c,q in zip(coeff(p,k),basis(k)))
def mat(columns):
    return s.Matrix(columns).T
def solve(M,r):
    R,piv=DomainMatrix.from_Matrix(M.row_join(r)).to_field().rref()
    assert M.cols not in piv, "inconsistent augmented system"
    R=R.to_Matrix()
    z=s.zeros(M.cols,1)
    for i,j in enumerate(piv):
        z[j]=R[i,-1]
    err=(M*z-r).applyfunc(s.expand)
    assert err==s.zeros(M.rows,1), [(j,e) for j,e in enumerate(err) if e!=0]
    return z,len(piv)

h=x*x/4+y*y+x**3/6-7*x*y*y/2+5*x**4/36-7*x*x*y*y/2+49*y**4/4
J=1-2*x+4*x*x-8*x**3
X,Y=-s.diff(h,y),s.diff(h,x)
O=jet((1-5*h)*J-s.Rational(1,2),3)
def L(p,n):
    return X*s.diff(p,x)+Y*s.diff(p,y)+n*I*O*p
Bv,_=solve(mat([coeff(L(p,2),3)+[s.diff(p,x).subs({x:0,y:0})] for p in basis(3)]),
           s.Matrix([0]*10+[1]))
B=sum(z*p for z,p in zip(Bv,basis(3)))
def residual(a,b,d,P,C):
    Zx=2*I*b-s.diff(d,y)+5*a
    Zt=J*s.diff(a,y)-s.diff(b,x)+5*d*J
    Zy=s.diff(d,x)-2*I*a*J+5*b
    eq=[O*Zy-Y*Zt-s.diff(P,x),Y*Zx-X*Zy-2*I*P,
        X*Zt-O*Zx-s.diff(P,y),s.diff(a,x)+s.diff(b,y)+2*I*d*J]
    return sum((coeff(e,3) for e in eq),[])+coeff(
        L(C,4)+a*s.diff(B,x)+b*s.diff(B,y)+2*I*d*J*B,2)+[
        s.sympify(a).subs({x:0,y:0}),s.sympify(b).subs({x:0,y:0})]
U=[(f,p) for f in 'abd' for p in basis(4)]
U += [('P',p) for p in basis(4)[10:]]+[('C',p) for p in basis(2)]
M=mat([residual(*(p if f==g else 0 for g in 'abdPC')) for f,p in U])
for sign in [1,-1]:
    rhs=-s.Matrix(residual(0,0,0,B,0))
    rhs[-2]=sign
    z,rk=solve(M,rhs)
    a,b,d,Q,C=[sum(w*p for w,(g,p) in zip(z,U) if f==g) for f in 'abdPC']
    P=B+Q
    # Substitute the complete polynomials into the equations independently.
    assert residual(a,b,d,P,C)==[0]*46+[sign,0]
    print("primary through degree 3; forced scalar through degree 2; signed torque", -sign)
    print("matrix:",M.shape,"rank:",rk,"verified residual coefficients:",M.rows)
    print("W.grad B through degree 2:",jet(a*s.diff(P,x)+b*s.diff(P,y)+2*I*d*J*P,2))
    print("orbit primitive C:",C)
    print("B through degree 3:",B)
```
