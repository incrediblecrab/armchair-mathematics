```python
import itertools as it
import numpy as np
import sympy as s
from scipy.optimize import linprog

Q = s.Rational
z = s.symbols("z", real=True)
a, b = Q(4,3), Q(17,6)
def rays(k):
    # z=(t+6)/3. Stagger the minus-rail columns about the intersection
    # of the two rail lines: t_minus+6 = k*(t_plus+6).
    return [(-3+2*z,-3+z), (-3+k*z,-3+2*k*z)]
def ev(x, e):
    return tuple(s.expand(f.subs(z,e)) for f in x)
def contacts(k):
    R = rays(k)
    V = [ev(x,e) for x in R for e in (a,b)]
    out = []
    for u,v in R:
        E = {a,b}
        F = [u,v,v.diff(z)*u-3*u.diff(z)*v]+[3*(u-h)*v-u*(v-j) for h,j in V]
        for f in F:
            for e in s.roots(f,z):
                if e.is_real and a<=e<=b:
                    E.add(e)
        out.extend(ev((u,v), e) for e in sorted(E,key=float))
    return out

def lp(X, sign):
    n=len(X)
    xy=np.array(X,dtype=float)
    pairs=list(it.combinations(range(n),2))
    M=np.zeros((2*n+1,n+len(pairs)))
    M[0,:n]=1
    for i,(u,v) in enumerate(xy):
        M[1+2*i:3+2*i,i]=[-u,-3*v]
    for j,(i,h) in enumerate(pairs,n):
        M[1+2*i:3+2*i,j]=xy[i]-xy[h]
        M[1+2*h:3+2*h,j]=xy[h]-xy[i]
    c=np.r_[sign*xy[:,0]**2,np.zeros(len(pairs))]
    rhs=np.eye(2*n+1)[0]
    res=linprog(c,A_eq=M,b_eq=rhs,method="highs-ds")
    return (None,None) if not res.success else (sign*res.fun,list(np.flatnonzero(res.x>1e-8)))

def exact_rational_witness(X, sign):
    val, active=lp(X,sign)
    n=len(X)
    pairs=list(it.combinations(range(n),2))
    M=s.zeros(2*n+1,n+len(pairs))
    for i,(u,v) in enumerate(X):
        M[0,i]=1
        M[1+2*i,i]=-u
        M[2+2*i,i]=-3*v
    for j,(i,h) in enumerate(pairs,n):
        for d in (0,1):
            M[1+2*i+d,j]=X[i][d]-X[h][d]
            M[1+2*h+d,j]=-M[1+2*i+d,j]
    rhs=s.eye(2*n+1)[:,0]
    y=M[:,active].gauss_jordan_solve(rhs)[0]
    assert all(v>0 for v in y) and M[:,active]*y==rhs
    print("verified rational witness",X,[(("p",i) if i<n else pairs[i-n],v) for i,v in zip(active,y)],
          "A =",sum(X[i][0]**2*v for i,v in zip(active,y) if i<n))

X=contacts(Q(1))
exact_rational_witness([X[i] for i in [0,1,3,7]],1)
exact_rational_witness([X[i] for i in [3,4,5,7]],-1)

def column_extremes(k):
    (up,vp),(um,vm)=rays(k)
    # The actual column masses are proportional to L dnu. Plus/minus
    # masses separately are proportional to fp dnu, fm dnu.
    fp=4*k*k*z/3-k
    fm=5-4*z/3
    L=fp+fm
    gp=1-5/k+(1+4/k)*z/3
    gm=1-5/k+(11-4*k)*z/3
    # In the rail basis (2,1),(1,2), these are the two tangential
    # loads after using rung rates fm/(k*z), fp/(k*z).
    for x,other,rate,g in [(rays(k)[0],rays(k)[1],fm/(k*z),gp),
                           (rays(k)[1],rays(k)[0],fp/(k*z),gm)]:
        for i in (0,1):
            assert s.cancel((1,3)[i]*x[i]-rate*(x[i]-other[i])-x[i].diff(z)*g)==0
    m,d=s.symbols("m d")
    def moment(poly):
        c=s.Poly(poly,z)
        return c.nth(0)+c.nth(1)*m+c.nth(2)*d
    sol=s.solve([moment(fp*gp),moment(fm*gm)],(m,d),dict=True)
    if len(sol)!=1: return
    m0,d0=sol[0][m],sol[0][d]
    var=d0-m0*m0
    if not (a<m0<b and 0<var<=(m0-a)*(b-m0)): return
    if not all(f.subs(z,j)>0 for f in (fp,fm) for j in (a,b)): return
    if not all(g.diff(z)>0 for g in (gp,gm)): return
    ext=[]
    for l,h in [(a,m0+var/(m0-a)),(m0-var/(b-m0),b)]:
        E=lambda f: ((h-m0)*f.subs(z,l)+(m0-l)*f.subs(z,h))/(h-l)
        A=E(fp*up**2+fm*um**2)/E(L)
        B=E(fp*vp**2+fm*vm**2)/E(L)
        assert A+B==Q(9,2) and E(fp*gp)==E(fm*gm)==0
        ext.append((l,h,A))
    return m0,var,ext

for k in sorted({Q(1),Q(9,10),Q(10,9),Q(21,20),Q(19,20),Q(49,50),Q(51,50),
                 *[Q(j,16) for j in range(10,24)]}):
    law=column_extremes(k)
    if law is None:
        print("stagger",k,"outside bounded column-moment regime")
        continue
    X=contacts(k)
    dl,du=lp(X,1)[0],lp(X,-1)[0]
    print("stagger",k,"m,var",law[:2],"two extremals",law[2],
          "dict sizes/extents",len(X),dl,du)
    if k==1 or (k!=1 and (min(v[2] for v in law[2])<dl or max(v[2] for v in law[2])>du)):
        print("sites",X)
```
