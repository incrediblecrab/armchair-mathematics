```python
import sympy as s
from sympy.polys.matrices import DomainMatrix

# Coordinates (x,theta,y), volume form dx dtheta dy.
# W contravariant = (a,d/(1+2x),b) times exp(2i theta).
x,y=s.symbols('x y')
I=s.I
n=2
h=x*x/4+y*y+x**3/6-7*x*y*y/2
def jet(p,k):
    return sum(c*x**i*y**j for (i,j),c in s.Poly(p,x,y).terms() if i+j<=k)
J=1-2*x+4*x**2-8*x**3
X,Y=-s.diff(h,y),s.diff(h,x)
O=jet((1-5*h)*J-s.Rational(1,2),2)
mons=lambda k:[(i,m-i) for m in range(k+1) for i in range(m+1)]
# Eliminate high-degree variables first to expose all restrictions at the ring.
cols=[(f,i,j) for m in range(3,-1,-1) for f in 'abdB'
      for i,j in mons(3) if i+j==m]
def column(f,i,j):
    a,b,d,B=[x**i*y**j if g==f else s.Integer(0) for g in 'abdB']
    zx=I*n*b-s.diff(d,y)+5*a
    zt=s.diff(a*J,y)-s.diff(b,x)+5*d*J
    zy=s.diff(d,x)-I*n*a*J+5*b
    eq=[O*zy-Y*zt-s.diff(B,x),Y*zx-X*zy-I*n*B,
        X*zt-O*zx-s.diff(B,y),s.diff(a,x)+s.diff(b,y)+I*n*d*J]
    return [s.Poly(e,x,y).coeff_monomial(x**u*y**v) for e in eq for u,v in mons(2)]
M=s.Matrix([column(*c) for c in cols]).T
R,pivs=DomainMatrix.from_Matrix(M).to_field().rref()
R=R.to_Matrix()
print("shape/rank/kernel:",M.shape,len(pivs),M.cols-len(pivs))
params={j:s.Symbol('%s%d%d'%cols[j]) for j in range(len(cols)) if j not in pivs}
sol={cols[j]:v for j,v in params.items()}
for k,j in enumerate(pivs):
    sol[cols[j]]=-sum(R[k,l]*v for l,v in params.items())
for f in 'abdB':
    print(f,'jet to order 1:',[(i,j,sol[f,i,j]) for i,j in mons(1)])
beta=sol['B',1,0]
a,b=sol['a',0,0],sol['b',0,0]
print("beta =",beta,"; a+2i b =",s.expand(a+2*I*b))
print("mean torque coefficient, with W=Re(w exp(2i theta)):",
      s.expand(-(a+2*I*b)*s.conjugate(beta)).as_real_imag()[0].simplify())
```
