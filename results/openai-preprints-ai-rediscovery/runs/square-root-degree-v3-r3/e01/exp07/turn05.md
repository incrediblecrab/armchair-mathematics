```python
from math import comb, isqrt, lcm
from fractions import Fraction as F
from functools import cache
from time import monotonic
from collections import Counter
import numpy as np
from scipy.optimize import linprog

@cache
def K(n,i,u):
    return sum((-1)**t*comb(i,t)*comb(n-i,u-t)
               for t in range(max(0,u-n+i),min(i,u)+1))

def allowed(a,b,u,v):
    # (a-u)*rho+b-v >= 0, rho=(a+sqrt(a*a+4*b))/2.
    q=a-u
    p=q*a+2*(b-v)
    D=a*a+4*b
    if q==0: return p>=0
    if q>0: return p>=0 or q*q*D>=p*p
    return p>=0 and p*p>=q*q*D

def shellcap(k):
    return F(sum(abs(k-2*i)*comb(k,i) for i in range(k+1)),2**k)

def minW(k,m,g):
    if not k: return F(0)
    q,t=divmod(m,k)
    return F(k*q*q+t*(2*q+1),g*g)

def run(h,l,a,b,T):
    # Work with all variables relevant: pruning dummies preserves the test.
    # Flip input signs to make all singleton coefficients nonnegative.
    if (h and (1,0) not in T) or (l and (0,1) not in T):
        return "irrelevant",None
    Q=10**8
    rr=(a*Q+isqrt((a*a+4*b)*Q*Q))//2
    ss=isqrt(rr*Q)
    ch,cl=F(Q,ss),F(Q,rr)
    n=h+l
    N=2**n
    pts=[(i,j) for i in range(h+1) for j in range(l+1)]
    mult=[comb(h,i)*comb(l,j) for i,j in pts]
    if sum(m*abs(ch*(h-2*i)+cl*(l-2*j))
           for m,(i,j) in zip(mult,pts))<=N:
        return "absolute",None
    # A singleton of a variable appearing only in terms of ordinary
    # degree <= d is a multiple of 1/2^(d-1). Its derivative is an
    # integer-valued polynomial of degree <= d-1 in the 0/1 coordinates,
    # whose uniform mean has that denominator. If the variable is
    # relevant its derivative is nonzero on at least 1/2^(d-1) of inputs.
    dh=max((u+v for u,v in T if u),default=1)
    dl=max((u+v for u,v in T if v),default=1)
    gh,gl=2**(dh-1),2**(dl-1)
    mh,ml=int(gh*shellcap(h)),int(gl*shellcap(l))
    xh,xl=ch/gh,cl/gl
    # Pareto-minimal integer (gh*A, gl*B) that could violate.
    cand=[]
    prev=ml+1
    for m in range(mh+1):
        need=max(0,(1-xh*m)//xl+1)
        if need<prev:
            cand.append((m,need))
            prev=need
        if not need: break
    if not cand: return "granularity",None
    directions={(1,0),(0,1),(1,1),(2,1),(3,1),(4,1),(1,2)}
    # Include normals to the edges of the downward-closed support hull.
    bdry=[(u,max(v for z,v in T if z==u)) for u in sorted({z for z,v in T})]
    for i,(u,v) in enumerate(bdry):
        for U,V in bdry[i+1:]:
            if v>V: directions.add((v-V,U-u))
    weights=[(x,y,max(x*u+y*v for u,v in T)) for x,y in directions]
    def energyok(m,p):
        H,L=minW(h,m,gh),minW(l,p,gl)
        if H+L>1: return False
        for x,y,D in weights:
            # Weighted total influence is at least the LHS, and at most
            # D times all energy except the exact singleton corrections.
            if (x*F(max(h,m),gh)+y*F(max(l,p),gl)
                +(D-x)*H+(D-y)*L>D): return False
        return True
    cand=[(m,p) for m,p in cand if energyok(m,p)]
    if not cand: return "energy",None
    # Integer shell counts z, and integer coordinates gh*A, gl*B.
    R=[[K(h,i,u)*K(l,j,v) for i,j in pts]+[0,0]
       for u,v in [(0,0)]+[t for t in pts if t not in T]]
    rhs=[N//2]+[0]*(len(R)-1)
    R.extend([[h-2*i for i,j in pts]+[N//(2*gh),0],
              [l-2*j for i,j in pts]+[0,N//(2*gl)]])
    rhs.extend([0,0])
    ub=mult+[mh,ml]
    lo=[0]*len(ub)
    mat=np.array(R,dtype=float)
    obj=np.zeros(len(ub))
    obj[-2:]=[-float(xh),-float(xl)]
    sol=linprog(obj,A_eq=mat,b_eq=rhs,bounds=list(zip(lo,ub)),method="highs")
    assert sol.success
    cols=list(zip(*R))
    def dual_data(raw,scale):
        y=[int(round(float(t)*scale)) for t in raw]
        nz=[(j,t) for j,t in enumerate(y) if t]
        dot=[sum(col[j]*t for j,t in nz) for col in cols]
        return sum(rhs[j]*t for j,t in nz),dot
    if -sol.fun<=1+1e-8:
        for scale in [10**8,10**13]:
            s,dot=dual_data(-sol.eqlin.marginals,scale)
            val=F(s+sum(max(0,-v)*k for v,k in zip(dot[:-2],ub[:-2])),scale)
            val+=max(0,xh-F(dot[-2],scale))*mh+max(0,xl-F(dot[-1],scale))*ml
            if val<=1: return "exact dual",None
    # Feasibility branch tree. Every infeasible leaf requires an integer
    # separating vector; solver status alone is never an exclusion.
    phasem=np.c_[np.vstack([mat,-mat]),-np.ones(2*len(R))]
    phaseb=np.r_[rhs,[-v for v in rhs]]
    phasec=np.r_[np.zeros(len(ub)),1.]
    nodes=0
    def tree(L,U):
        nonlocal nodes
        nodes+=1
        if nodes>350 or monotonic()>deadline: return "budget",None
        sol=linprog(phasec,A_ub=phasem,b_ub=phaseb,
                    bounds=list(zip(L,U))+[(0,None)],method="highs")
        if not sol.success: return "solver",None
        if sol.fun>1e-8:
            y=sol.ineqlin.marginals
            for scale in [10**7,10**12]:
                s,dot=dual_data(y[:len(R)]-y[len(R):],scale)
                bot=sum(v*(i if v>=0 else j) for v,i,j in zip(dot,L,U))
                top=sum(v*(j if v>=0 else i) for v,i,j in zip(dot,L,U))
                if not bot<=s<=top: return "excluded",None
            return "no separator",None
        vec=sol.x[:-1]
        z=[int(round(t)) for t in vec]
        errs=[abs(t-u) for t,u in zip(vec,z)]
        i=int(np.argmax(errs))
        if errs[i]<1e-7:
            if (all(i<=t<=j for t,i,j in zip(z,L,U)) and
                all(sum(v*t for v,t in zip(row,z))==s for row,s in zip(R,rhs))):
                return "integer profile",(F(z[-2],gh),F(z[-1],gl))
            return "rounding",None
        k=int(np.floor(vec[i]))
        if not L[i]<=k<U[i]: return "branch error",None
        u=U.copy()
        u[i]=k
        res=tree(L,u)
        if res[0]!="excluded": return res
        v=L.copy()
        v[i]=k+1
        return tree(v,U)
    for m,p in cand:
        L=lo.copy()
        L[-2:]=[m,p]
        result=tree(L,ub)
        if result[0]!="excluded": return result
    return "integer exclusion",None

deadline=monotonic()+265
for n in range(2,15):
    counts=Counter()
    left=[]
    for h in range(n+1):
        l=n-h
        pts=[(u,v) for u in range(h+1) for v in range(l+1)]
        seen=set()
        for a,b in pts:
            if a+b<2: continue
            T=frozenset((u,v) for u,v in pts if allowed(a,b,u,v))
            if T in seen: continue
            seen.add(T)
            result,v=run(h,l,a,b,T)
            counts[result]+=1
            if result not in ["irrelevant","absolute","granularity","energy",
                              "exact dual","integer exclusion"]:
                left.append((h,a,b,result,str(v)))
            if monotonic()>deadline: break
        if monotonic()>deadline: break
    print(n,"complete" if monotonic()<=deadline else "partial",
          dict(counts),"unexcluded:",left,flush=True)
    if monotonic()>deadline: break
```
