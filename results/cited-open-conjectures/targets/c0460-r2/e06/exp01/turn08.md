```python
from math import isqrt
from fractions import Fraction
from collections import Counter
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# Extend the maximum direct star first to a maximal direct forest, then
# to an endpoint tree. Let p be the number of direct components and C
# the number of nondirect corridors. The tree uses p-1 <= C of them.
# Also p <= sum_i 1/(a_i+1), by summing separately in each component.
#
# Realize this as a spanning tree of the original reduced graph: split
# each omitted corridor in the middle and append the tails. All branches
# added to the endpoint tree have depth <=1 except one depth-2 branch per
# length-4 loop or length-2 tail. If there are q exceptions, the diameter
# increases by <= 2+min(q,2). Each exception contributes >=1/2 beyond
# Rlo: a long tail gains 1/sqrt(2)-(1-1/sqrt(2))/sqrt(d) >= 1/2;
# a length-4 loop gains 1. Each length-3 tree corridor separately
# contributes another 1/2. Thus, writing t=p-1, a star certificate is
# 2(rad-1-R) <= h-g+min(g,2)+t-2*Rlo.
# The path can also miss sum_C (g_C-2)_+ endpoint vertices, yielding
# 2(rad-1-R) <= 2h-1-sum_i w_i-2*Rlo by the log's component inequality.

def test(k):
    K,J,T,U,F = 2*k-2,6*(2*k-2),10000,10**8,10**6
    top=K+3
    def roots(q):
        return np.array([0]+[isqrt(q*q//d) for d in range(1,2*top+1)],dtype=np.int64)
    u,lo,ou=roots(T),roots(U),roots(1000)
    y=np.maximum(0,ou[2]-ou-1)
    p=np.zeros_like(y)
    p[3]=13
    p[4:]=np.minimum(2*y[3]*y[4:]//1000-13,(2*y[4]*y[4:]-y[4]**2)//1000)
    E=slice(3,top+1)
    assert np.all(1000*(p[E,None]+p[None,E])<=2*y[E,None]*y[None,E])
    c,b,a=np.array([(c,b,a) for c in range(2,K+3) for b in (0,1)
                    if c+b>=3 for a in range(c+1)],dtype=np.int64).T
    s,d=c-2,c+b
    wJ=np.where(a<3,J*a//(a+1),J+6*(a-3)*s)
    hJ=J*(a-2*b)//2-wJ
    non=(c-a)*(u[2]+1-u[d])**2+b*(T-u[d])**2
    B=(c*(ou[2]+1-ou[d])**2+b*(1000-ou[d])**2+999)//1000
    old=1000*(J*(B-a*p[d])+520*hJ)
    twiceR=a*(U//d)+2*((c-a)*lo[2*d]+b*lo[d])
    ends=(a<=3)|(a==c)
    neg=-10**16

    def upper(v,s,tar):
        if np.any(v[s==0]>0): return None
        M=np.full(K+1,neg,dtype=np.int64)
        np.maximum.at(M,s,v)
        ix=np.nonzero(M[1:]!=neg)[0]+1
        den=max(K*int(M[t])//int(t) for t in ix)
        if den<=tar: return den-tar
        dp=np.full(K+1,neg,dtype=np.int64)
        dp[0]=0
        for t in range(1,K+1):
            js=ix[ix<=t]
            if len(js): dp[t]=np.max(M[js]+dp[t-js])
        return int(dp[K])-tar

    def solve(D,g):
        # Include every allowed direct degree for LP rounding and the final DP.
        idx=np.nonzero((d<=D) if g is None else ((d<=D)&(a<=g)))[0]
        ai,di,si=a[idx],d[idx],s[idx]
        fD=di==D
        fG=(ai==g) if g is not None else np.zeros(len(idx),dtype=bool)
        if not np.any(fD) or (g is not None and not np.any(fG)):
            return Fraction(-1),None
        stars=[2*U-(U*wJ[idx]//J)-twiceR[idx]]
        constants=[1]
        if g is not None:
            v=g-min(g,2)
            stars.extend([U+(c[idx]-ai)*(U//2)-twiceR[idx],
                          U+(U+ai)//(ai+1)-twiceR[idx]])
            constants.extend([v,v+1])
        nd,ns=D-2,len(stars)
        la,al,den,fd,fg=nd,nd+1,nd+1+ns,nd+2+ns,nd+3+ns
        I,L=np.triu_indices(nd,1)
        pair=(u[I+3]+1-u[L+3])**2
        n=len(idx)
        A=np.zeros((n+len(I)+1,fg+1))
        rhs=np.zeros(len(A))
        r=np.arange(n)
        A[r,di-3]=ai
        A[r,la]=hJ[idx]/J
        for j,st in enumerate(stars): A[r,al+j]=(st-non[idx])/U
        A[r,den]=-si
        A[r,fd]=-fD.astype(float)
        A[r,fg]=-fG.astype(float)
        rhs[r]=-non[idx]/U-np.where(si==0,0.00002,0)
        r=np.arange(n,n+len(I))
        A[r,I]=A[r,L]=-1
        rhs[r]=-pair/U
        A[-1,la:den]=1
        rhs[-1]=1
        obj=np.zeros(fg+1)
        obj[la]=D-k
        obj[al:den]=[D-x for x in constants]
        obj[den:]=[K,1,1]
        sol=linprog(obj,A_ub=A,b_ub=rhs,bounds=[(0,None)]*nd+
                    [(0,1)]*(1+ns)+[(None,None),(None,0),
                    (None,0) if g is not None else (0,0)],method="highs")
        if not sol.success: return None,sol.message
        z=np.maximum(0,np.rint(U*sol.x[:nd]).astype(np.int64))
        if len(I):
            z+=max(0,(int(np.max(pair-z[I]-z[L]))+1)//2)
            assert np.all(z[I]+z[L]>=pair)
        coef=[max(0,min(F,round(F*x))) for x in sol.x[la:den]]
        while sum(coef)>F:
            j=coef.index(max(coef));coef[j]-=1
        lam,*alpha=coef
        nums=(F-sum(alpha))*non[idx]
        for j,st in enumerate(stars): nums=nums+alpha[j]*st
        v=J*((nums+F-1)//F+ai*z[di-3])+(U//F)*lam*hJ[idx]
        offD=min(0,round(J*U*sol.x[fd]))
        offG=min(0,round(J*U*sol.x[fg]))
        v=v-offD*fD-offG*fG
        tar=J*(U//F)*((F-sum(coef))*D+lam*k+
                       sum(x*y for x,y in zip(alpha,constants)))-offD-offG
        bd=upper(v,si,tar)
        return (None if bd is None else Fraction(bd,J*U)),(lam,alpha,list(map(int,z)))

    counts=Counter()
    bad=[]
    worst=None
    for D in range(3,top+1):
        m=(d<=D)&ends
        bd=upper(old[m],s[m],1000*J*(480*D+520*k))
        assert bd is not None
        if bd<=0: continue
        v,mix=solve(D,None)
        if v is not None and v<=0:
            counts["closed without g split"]+=1
            if worst is None or v>worst[0]: worst=(v,D,None,mix)
            continue
        counts["D split"]+=1
        for g in range(D+1):
            v,mix=solve(D,g)
            if v is not None and v<=0:
                counts["closed after g split"]+=1
                if worst is None or v>worst[0]: worst=(v,D,g,mix)
            else: bad.append((D,g,str(v),mix))
    return counts,worst,bad

start=monotonic()
for k in range(68,131):
    st,w,v=test(k)
    print("rank",k,dict(st),"largest bound on closed old-live buckets",
          (str(w[0]),*w[1:]) if w else None,"unclosed",v[:8],flush=True)
    if v or monotonic()-start>210: break
```
