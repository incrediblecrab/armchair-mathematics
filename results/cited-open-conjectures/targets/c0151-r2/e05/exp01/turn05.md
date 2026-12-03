```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
from itertools import combinations, product
from fractions import Fraction as F
import numpy as np
from scipy.optimize import minimize
import sympy as sp

# Remove BOTH balanced-T4 calibration constraints: can a graph-specific PSD
# kernel rescue the witness? Certify failure by a rational Frobenius dual B.
# For part sizes (s,s,t,t), B has five orbits on ordered vertex pairs.
def instance(s,t):
    w = (s,s,t,t)
    n = sum(w)
    pairs = list(combinations(range(4),2))
    m = sum(w[i]*w[j] for i,j in pairs)
    def orbit(x,y):
        if x==y: return int(x>=2)
        if x<2 and y<2: return 2
        if x>=2 and y>=2: return 3
        return 4
    V = np.zeros(5,dtype=np.int64)
    C = np.zeros((4,5),dtype=np.int64)
    for x,y in product(range(4),repeat=2):
        k=orbit(x,y)
        V[k]+=w[x]*w[y]
        for i,j in pairs:
            u=[int(h==i)-int(h==j) for h in range(4)]
            e=[int(h in (i,j)) for h in range(4)]
            f=[1-h for h in e]
            C[:,k]+=w[x]*w[y]*w[i]*w[j]*np.array([
                u[x]*u[y],e[x]*e[y],e[x]*f[y],f[x]*f[y]])
    return n,m,V,C

def probe(s,t):
    n,m,V,C=instance(s,t)
    A=np.array([0,0,1,1,1],dtype=np.int64)
    W=V/n**2
    T=C/(m*n**2)
    def feas(b):
        u,p,q,r=T@b
        return np.array([u,p+r-np.hypot(p-r,2*q)])
    def jac(b):
        u,p,q,r=T@b
        h=np.hypot(p-r,2*q)
        return np.stack((T[0],T[1]+T[3]-((p-r)*(T[1]-T[3])+4*q*T[2])/max(h,1e-30)))
    b0=.75*np.ones(5)+.01*(1-A)
    fit=minimize(lambda b: np.dot(W,(b-A)**2),b0,jac=lambda b: 2*W*(b-A),
                 constraints=[dict(type="ineq",fun=feas,jac=jac)],method="SLSQP",
                 options=dict(ftol=5e-15,maxiter=300))
    b=fit.x
    pred=2*np.dot(W,A*b)-np.dot(W,b*b)-9/16
    if pred<1e-13: return pred,None
    # SLSQP merely suggests B. Only these integer checks certify a lower bound.
    for den in list(range(1,401))+[1000,3000,10000,30000,10**5,10**6,10**7,10**8]:
        base=np.rint(den*b).astype(np.int64)
        for inc in (0,1,2,3):
            h=[int(z) for z in base+inc*(1-A)]
            U,P,Q,R=[sum(int(c)*v for c,v in zip(row,h)) for row in C]
            if min(U,P,R)<0 or P*R<Q**2: continue
            lb=F(sum(int(v)*(2*den*int(a)*x-x*x) for v,a,x in zip(V,A,h)),den**2)
            if lb>F(9*n*n,16):
                return pred,(den,h,(U,P,Q,R),lb)
    return pred,None

pairs=sorted({(s,t) for s in range(1,16) for t in range(s+1,36)
              if sp.gcd(s,t)==1 and 32*(s*s+4*s*t+t*t)>=9*(2*s+2*t)**2},
             key=lambda p:(sum(p),p))
first=None
for s,t in pairs:
    pred,cert=probe(s,t)
    if s+t<=10 or cert:
        print("part sizes",(s,s,t,t),"numerical unrestricted dual excess / n²",
              format(pred,".10g"),"exact obstruction:",bool(cert))
    if cert:
        first=(s,t,cert); break

if first:
    s,t,(d,h,gram,lb)=first
    n,m,V,C=instance(s,t)
    U,P,Q,R=gram
    print("B orbit order: same small part, same large part, different small parts,"
          " different large parts, cross size.")
    print("B numerators",h,"denominator",d,"orbit multiplicities",V.tolist())
    print("Integer moment rows U,P,Q,R:",C.tolist())
    print("Moment numerators:",gram,"2x2 determinant",P*R-Q*Q)
    print("All PSD kernels have <B,Y> >= 0; exact lower bound"
          " 2<A,B>-||B||² =",lb,"target",F(9*n*n,16),"excess",lb-F(9*n*n,16))
    print("Six-draw target upper bound, all kernels:",F(2*m,n*n)**2*(F(9,16)-lb/n**2))
    z=sp.symbols("z")
    quotient=sp.Matrix(4,4,lambda i,j: [s,s,t,t][j] if i!=j else 0)
    char=sp.factor(z**(n-4)*quotient.charpoly(z).as_expr())
    lam=(s+t+sp.sqrt((s+t)**2+12*s*t))/2
    print("n,m,delta,omega",n,m,F(2*m,n*n),4,"adjacency characteristic polynomial",char)
    print("s+ =",sp.expand(lam**2),"paper slack =",sp.simplify(sp.Rational(9*n*n,16)-lam**2))
else:
    print("No rational unrestricted obstruction recovered in",len(pairs),
          "instances; the calibrated-kernel obstruction from turn 4 stands.")
```
