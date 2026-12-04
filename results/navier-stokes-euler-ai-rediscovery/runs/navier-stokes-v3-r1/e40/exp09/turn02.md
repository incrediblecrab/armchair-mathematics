```python
import sympy as s
from sympy.polys.matrices import DomainMatrix
x,y=s.symbols('x y')
I=s.I
mons=lambda k:[(i,m-i) for m in range(k+1) for i in range(m+1)]
h=x*x/4+y*y+x**3/6-7*x*y*y/2
J=sum((-2*x)**k for k in range(4))
def trunc(p,k):
    return sum(c*x**i*y**j for (i,j),c in s.Poly(p,x,y).terms() if i+j<=k)
X,Y=-s.diff(h,y),s.diff(h,x)
O=trunc((1-5*h)*J-s.Rational(1,2),3)
def vec(eq,k):
    polys=[s.Poly(e,x,y) for e in eq]
    return [p.coeff_monomial((u,v)) for p in polys for u,v in mons(k)]
def deg(m):
    return [(f,i,j) for f in 'abdB' for i,j in mons(m) if i+j==m]
cols=deg(4)+deg(3)+deg(2)+[('H',i,j) for i,j in mons(4) if i+j==4]+deg(1)+deg(0)
def column(f,i,j):
    q=x**i*y**j
    if f=='H':
        # H = beta*h_4. At the ring (Z^x,Z^theta,Z^y)=(4i,-8,2)*beta.
        qx,qy=s.diff(q,x),s.diff(q,y)
        return vec([8*qx,4*I*qx+2*qy,8*qy,0],3)
    a,b,d,B=[q if g==f else s.Integer(0) for g in 'abdB']
    zx=2*I*b-s.diff(d,y)+5*a
    zt=s.diff(a*J,y)-s.diff(b,x)+5*d*J
    zy=s.diff(d,x)-2*I*a*J+5*b
    return vec([O*zy-Y*zt-s.diff(B,x),Y*zx-X*zy-2*I*B,
                X*zt-O*zx-s.diff(B,y),s.diff(a,x)+s.diff(b,y)+2*I*d*J],3)
M=s.Matrix([column(*c) for c in cols]).T
R,pivs=DomainMatrix.from_Matrix(M).to_field().rref()
R=R.to_Matrix()
pars={j:s.Symbol('%s%d%d'%cols[j]) for j in range(len(cols)) if j not in pivs}
sol={cols[j]:v for j,v in pars.items()}
for k,j in enumerate(pivs):
    sol[cols[j]]=-sum(R[k,l]*v for l,v in pars.items())
print("augmented shape,rank:",M.shape,len(pivs))
print("H and ring/linear jet restrictions:")
for c in cols:
    if c[0]=='H' or c[1]+c[2]<=1:
        if sol[c]!=s.Symbol('%s%d%d'%c):
            print(c,'=',sol[c])
# Left cokernel of scalar transport through degree 2 includes corrections
# from the orbit speed AND the variation of theta along the orbit.
basis=[x**i*y**j for i,j in mons(2)]
L=s.Matrix([vec([X*s.diff(q,x)+Y*s.diff(q,y)+4*I*O*q],2) for q in basis]).T
left=L.T.nullspace()
print("L4 basis:",basis,"left obstruction:",[z.T for z in left])
# The first nontrivial orbit integral is the resonant coefficient of W.grad B.
def field(f,k):
    return sum(sol[f,i,j]*x**i*y**j for i,j in mons(k))
def prodcoeff(p,q):
    p=s.Poly(p,x,y).as_dict(); q=s.Poly(q,x,y).as_dict()
    return s.Matrix([sum(c*q.get((i-u,j-v),0) for (u,v),c in p.items())
                     for i,j in mons(2)])
B=field('B',3)
S=prodcoeff(field('a',2),s.diff(B,x))+prodcoeff(field('b',2),s.diff(B,y))+2*I*prodcoeff(field('d',2)*J,B)
obs=s.expand(left[0].dot(S))
print("corrected four-mode obstruction =",s.collect(obs,s.Symbol('B10')))
```
