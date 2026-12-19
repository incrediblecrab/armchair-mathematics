```python
import itertools
import numpy as np
import sympy as s
from scipy.optimize import linprog

# Exact optimum on the *unshifted* six sites, using the active cables from turn 1.
r=s.Rational
X=[(-1,1),(-1,-1),(r(1,4),1),(r(1,4),-r(31,16)),(1,1),(1,-1)]
X=[s.Matrix(x) for x in X]
k=r(5,11)
E=[(0,1),(0,3),(1,2),(1,3),(2,3),(3,4),(3,5),(4,5)]
T=s.zeros(14,14)
for i,x in enumerate(X):
    T[2*i,i]=-x[0]; T[2*i+1,i]=-16*x[1]
    T[12,i]=1; T[13,i]=x[0]**2-k*x[1]**2
for h,(i,j) in enumerate(E,6):
    T[2*i:2*i+2,h]=X[i]-X[j]
    T[2*j:2*j+2,h]=X[j]-X[i]
rhs=s.eye(14)[:,12]
pJ=T.inv()*rhs
assert T*pJ==rhs and min(pJ)>0
obj=s.Matrix([x[0]**2 for x in X]+[0]*8)
y=T.T.inv()*obj
# The last equality was A-kB=0.  Subtract its multiplier to get
# the objective (1-y[-1])*A+y[-1]*kB on arbitrary feasible designs.
U=[s.Matrix(y[2*i:2*i+2]) for i in range(6)]
assert 0<=y[-1]<=1
assert min((U[i]-U[j]).dot(X[i]-X[j]) for i,j in itertools.combinations(range(6),2))>=0
C0=obj.dot(pJ)
assert C0==y[12]
print("unshifted six exact optimum",C0,"alpha",1-y[-1])

# Check whether the SAME three-hinge certificate is worth verifying on
# the whole rate interval 16 <= rho < infinity. Use t=1/rho to keep the
# system nonsingular at infinity. These samples are only reconnaissance.
def parameters(t):
    H,D,R=(-1.,1.),(.25,-31/16),(1.,1.)
    a=10-11*t; b=14-13*t
    l=-14/(a+np.sqrt(a*a-84*(1-t)))
    n=18/(b+np.sqrt(b*b-180*(1-t)))
    L=(l,-(7+3*l)/4); N=(n,-(9-5*n)/4); M=(4/(16-47*t),1.)
    def K(h,x):
        u,v=x
        return ((1-t)*u-h[0])*v+t*h[1]*u
    rows=[]; rhs=[]
    for x,left in [(H,1),(L,1),(D,0),(M,0),(R,0),(N,0)]:
        u,v=x
        rows.append([u*u-5/11*v*v,u,v,u*v,K(D,x) if left else 0.,-1.])
        rhs.append(-5/11*v*v)
    mat=np.array(rows)
    alpha,c,d,w,e,C=np.linalg.solve(mat,rhs)
    def gap(x,left,h,beta):
        u,v=x
        return C-(alpha*u*u+(1-alpha)*5/11*v*v+c*u+d*v+w*u*v+left*e*K(D,x)+beta*K(h,x))
    def quadratic_coeff(x,y,left,h,beta):
        du,dv=np.subtract(x,y)
        return alpha*du**2+(1-alpha)*5/11*dv**2+(w+(left*e+beta)*(1-t))*du*dv
    cells=[([H,L,D,M],1,H,0),([D,N,R,M],0,R,0),
           ([H,(-1.25,0.),(-1.25,-13/16),L],1,H,-1),
           ([N,(1.25,-11/16),(1.25,0.),R],0,R,2)]
    checks=[alpha,1-alpha,e]
    for cell,left,h,beta in cells:
        for x,y in zip(cell,cell[1:]+cell[:1]):
            gx,gy=(gap(z,left,h,beta) for z in [x,y])
            # Twice the middle Bernstein coefficient of C-F.
            checks.append(gx+gy+quadratic_coeff(x,y,left,h,beta))
            if abs(x[0])==1.25: checks.append(gx)
    # Primal positivity with two bridge weights.
    def raw(e,g):
        f=e*np.subtract(H,D); h=g*np.subtract(R,D)
        return np.concatenate([np.linalg.solve(np.array([x,y]).T,[v[0],t*v[1]])
                               for x,y,v in [(H,L,f),(D,M,-f-h),(R,N,h)]])
    P=np.column_stack([raw(1,0),raw(0,1)])
    xy=np.array([H,L,D,M,R,N])
    bridge=np.linalg.solve(np.vstack([P.sum(axis=0),(xy[:,0]**2-5/11*xy[:,1]**2)@P]),[1,0])
    checks.extend(bridge); checks.extend(P@bridge)
    return C,min(checks),np.linalg.det(mat),int(np.argmin(checks))
samples=[parameters(t) for t in np.linspace(0,1/16,257)]
print("sampled (value, least strict margin, contact determinant, tightest index) at infinity and 16:",
      samples[0],samples[-1])
print("minimum strict margin across interval:",min(s[1] for s in samples))
```
