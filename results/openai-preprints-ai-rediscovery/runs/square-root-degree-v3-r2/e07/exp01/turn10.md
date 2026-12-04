```python
from itertools import product
from math import comb, gcd, lcm
from functools import reduce
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

# Project the even/odd extension onto one m-coordinate face, allowing all
# outside coordinates to be unrestricted. For an S_m-invariant function the
# even and odd face data together are just m+1 occupancy signs. Their signed
# parity moments z_s are Walsh numerators for fixed s-subsets of the face.
# As functions of the outside bits they have degree <= 7-s. Crucially this
# gives linear constraints on the layer distributions of the *joint* face
# data: a product of moments has degree at most the sum of their degree caps.
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0
def K(n,k,h):
    return sum((-1)**i*C(h,i)*C(n-h,k-i) for i in range(k+1))

def screen(m):
    l=16-m
    f=np.array(list(product((-1,1),repeat=m+1)),dtype=np.int64)
    w=np.array([C(m,h) for h in range(m+1)])
    score=np.array([f@(w*(16-2*j-2*np.arange(m+1))) for j in range(l+1)])
    Z=[]
    for s in range(m+1):
        col=f@np.array([K(m,h,s) for h in range(m+1)],dtype=np.int64)
        Z.append(col//int(np.gcd.reduce(col)))
    moments=[]
    def extend(v,last,d,par,word):
        for s in range(last,m+1):
            dd=d+7-s
            if dd>=l: continue
            pp=(par+1+s)%2
            # Integer vector arithmetic, with explicit bound before int64 mul.
            assert int(np.max(abs(v)))*int(np.max(abs(Z[s])))<2**62
            z=v*Z[s]
            g=int(np.gcd.reduce(z))
            if not g: continue
            z=z//g
            for k in range(dd+1,l+1):
                if k%2!=pp: continue  # automatic under antipodal negation
                kval=np.array([K(l,k,j) for j in range(l+1)],dtype=np.int64)
                kval//=int(np.gcd.reduce(kval))
                assert int(np.max(abs(kval)))*int(np.max(abs(z)))<2**62
                row=kval[:,None]*z[None,:]
                moments.append((word+(s,),k,row))
            extend(z,s,dd,pp,word+(s,))
    extend(np.ones(len(f),dtype=np.int64),0,0,0,())
    # x[j,p] is the unconditional probability of outside weight j and
    # local table p. The support function below gives an exact certified
    # bound even if the LP solution is numerically inaccurate.
    mass=np.array([C(l,j) for j in range(l+1)],dtype=np.int64)
    norm=np.repeat(np.eye(l+1),len(f),axis=1)
    def bound(ms):
        A=np.array([row.ravel() for _,_,row in ms],dtype=np.int64)
        scales=np.max(abs(A),axis=1)
        res=linprog(-score.ravel(),A_eq=np.vstack((norm,A/scales[:,None])),
                    b_eq=np.r_[mass/(2**l),np.zeros(len(ms))],bounds=(0,None),method="highs")
        if not res.success: return res.message
        y=-res.eqlin.marginals[l+1:]
        cert=[]
        for i in np.flatnonzero(abs(y)>1e-10):
            a=Fraction(float(y[i])).limit_denominator(10**7)/int(scales[i])
            cert.append((int(i),a))
        den=lcm(*(a.denominator for _,a in cert))
        diff=score.astype(object)*den
        for i,a in cert:
            diff-=ms[i][2].astype(object)*(a.numerator*(den//a.denominator))
        cap=Fraction(sum(int(c)*int(v) for c,v in zip(mass,diff.max(axis=1))),65536*den)
        return (round(float(cap),10),"excludes" if cap**2<7 else "open",
                len(cert),str(cap) if len(str(cap))<60 else "large rational")
    print("S_"+str(m),"remaining bits",l,"joint moment constraints",len(moments),
          "singleton cap (first moments, all products)",
          bound([e for e in moments if len(e[0])==1]),bound(moments),flush=True)

for m in (6,5,4,3):
    screen(m)
```
