```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
from itertools import combinations_with_replacement
from math import gcd, pi
from functools import reduce
from fractions import Fraction as F
import numpy as np
from scipy.optimize import minimize_scalar
import sympy as sp

# Test whether unequal part sizes defeat even a graph-specific kernel without
# the T4 calibration. No 00 pattern occurs here. The kernel consists of an
# antisymmetric scalar and a symmetric 2x2 PSD matrix on endpoint/nonendpoint.
# Searches are numerical; both successful witnesses and obstructions are
# accepted only by the integer checks below.
A = np.ones((4,4),dtype=np.int64)-np.eye(4,dtype=np.int64)
theta = np.arange(72)*pi/72
def symdir(x):
    c,s = np.cos(x),np.sin(x)
    return np.stack((c*c,c*s,s*s),axis=-1)
dirs = symdir(theta)

def test(w):
    n=sum(w); v=np.array(w); W=v[:,None]*v[None,:]
    d=v*(n-v); m=int(sum(d))//2
    P=W.copy(); np.fill_diagonal(P,d)
    U=2*np.diag(d)-P
    Q=d[:,None]+d[None,:]-2*P
    R=m-P-Q
    matrices=np.array([U,P,Q,R])
    M=matrices.reshape(4,-1)/m
    weights=W.ravel()/n**2
    H=(M*weights)@M.T
    f=M@(weights*A.ravel())
    aa=2*m/n**2
    def profile(D):
        D=np.atleast_2d(D)
        h=D@H[1:,0]
        j=np.sum((D@H[1:,1:])*D,axis=1)
        l=D@f[1:]
        u=np.maximum(-f[0]/H[0,0],0)*np.ones_like(h)
        b=np.maximum(-l/j,0)
        det=H[0,0]*j-h*h
        u2=(h*l-j*f[0])/det
        b2=(h*f[0]-H[0,0]*l)/det
        ys=np.stack([aa+f[0]*u,aa+l*b,np.where((u2>=0)&(b2>=0),aa+f[0]*u2+l*b2,np.inf)])
        i=np.argmin(ys,axis=0); k=np.arange(len(h))
        return ys[i,k],np.choose(i,[u,0*u,u2]),np.choose(i,[0*b,b,b2])
    sample=profile(dirs)[0]
    best=None
    for j in np.flatnonzero((sample<=np.roll(sample,1))&(sample<=np.roll(sample,-1))):
        x=theta[j]
        fit=minimize_scalar(lambda t: float(profile(symdir(t))[0][0]),
                            bounds=(x-pi/72,x+pi/72),method="bounded",
                            options=dict(xatol=1e-13))
        val,al,be=profile(symdir(fit.x))
        item=(float(val[0]),float(al[0]),float(be[0]),float(fit.x))
        if best is None or item<best: best=item
        if best[0]<9/16-1e-8: break
    val,al,be,x=best
    # Rational PSD witness: alpha*u*u' + beta*(h*e+k*f)*(h*e+k*f)'.
    # All products with squared denominators are Python integers.
    Wo=W.astype(object); mats=matrices.astype(object)
    if val<9/16:
        for ds,cs in [(32,128),(256,4096),(4096,2**20),(2**18,2**32)]:
            h,k=round(ds*np.cos(x)),round(ds*np.sin(x))
            a,b=round(cs*al),round(cs*be)
            den=m*cs*ds**2
            N=den*A.astype(object)+a*ds**2*mats[0]+b*(h*h*mats[1]+h*k*mats[2]+k*k*mats[3])
            norm=int((Wo*N*N).sum())
            if 16*norm<=9*n*n*den*den:
                return "witness",val,(a,b,cs,h,k,ds,F(norm,den*den))
    # If B has nonnegative inner product with every averaged PSD kernel, then
    # ||A+Y||² >= <A,B>²/||B||². The four integer moments check this for
    # the whole cone, not just for the rank-one kernel used in discovery.
    B=A+(np.array([al,*list(be*symdir(x))])@M).reshape(4,4)
    for den in [32,128,512,2048,8192,2**16,2**20,2**26,2**34]:
        base=np.rint(den*B).astype(np.int64).astype(object)
        for t in (0,1,2,4,8,16):
            Z=base+t*np.eye(4,dtype=np.int64)
            a,p,q,r=[int((z*Wo*Z).sum()) for z in mats]
            if min(a,p,r)<0 or 4*p*r<q*q: continue
            dot=int((Wo*A*Z).sum()); norm=int((Wo*Z*Z).sum())
            if dot>0 and 16*dot*dot>9*n*n*norm:
                return "obstruction",val,(den,Z.tolist(),(a,p,q,r),F(dot*dot,norm))
    return "unresolved",val,None

ws=sorted((w for w in combinations_with_replacement(range(1,38),4)
           if sum(w)<=48 and reduce(gcd,w)==1 and len(set(w))>1
           and 16*(sum(w)**2-sum(x*x for x in w))>=9*sum(w)**2),
          key=lambda w:(sum(w),w))
counts={}; unresolved=[]
for w in ws:
    status,val,cert=test(w)
    counts[status]=counts.get(status,0)+1
    if w==(1,1,2,2): print("K_1,1,2,2 without T4 calibration:",status,cert,flush=True)
    if status=="unresolved": unresolved.append((val-9/16,w))
    if status=="obstruction":
        n=sum(w); m=(n*n-sum(x*x for x in w))//2; den,Z,mom,lb=cert
        print("All-kernel obstruction:",w,"n,m,density,omega",n,m,F(2*m,n*n),4)
        print("Dual B on the four classes:",Z,"/",den,"moments U,P,Q+Q',R:",mom)
        print("Norm lower bound",lb,"excess",lb-F(9*n*n,16),
              "six-draw target upper bound",F(2*m,n*n)**2*(F(9,16)-lb/n**2))
        z=sp.symbols("z")
        pol=(sp.Matrix(A.tolist())*sp.diag(*w)).charpoly(z).as_poly()
        intervals=pol.intervals(eps=sp.Rational(1,10**12))
        pos=[(a,b,k) for (a,b),k in intervals if a>0]
        assert sum(k for a,b,k in pos)==1
        print("Actual charpoly:",z**(n-4)*sp.factor(pol.as_expr()),
              "s+ is the square of the unique positive root; root interval:",pos)
        print("Certified lower bound on paper slack:",
              sp.Rational(9*n*n,16)-sum(k*b*b for a,b,k in pos))
        break
print("Integer-certified counts:",counts,"of",len(ws),"scheduled",
      "largest unresolved numerical excesses:",sorted(unresolved,reverse=True)[:5])
```
