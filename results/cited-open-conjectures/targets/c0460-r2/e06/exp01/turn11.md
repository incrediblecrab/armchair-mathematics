```python
from math import isqrt
from fractions import Fraction as F
from collections import Counter
from functools import lru_cache
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# A stronger credit for the same direct-star forest. Choose centers B,
# take a spanning forest on the direct graph induced by B, and attach one
# star edge to every noncenter having a center neighbor. Extend to a
# maximal direct forest, then to an endpoint tree. Every tree path misses
# at least leaves-2 = sum_v (deg_tree(v)-2)_+ endpoints, hence at least
#     (# attached noncenters) - 2*(# components induced by B).
# This construction does not require the f-factor minimizer to realize a
# particular center assignment. The bound holds for every direct graph.
#
# For Bernoulli(p) centers, the expected upper bound on the component
# count is sum_i E[1_{i in B}/(1+deg_B(i))]. Conditional on i in B,
# deg_B(i) is Bin(a_i,p), so the entire credit is vertex-separable.
# For deterministic B={d>=j}, use the secant 1/(1+x)<=1-x/(1+d).
# This credits high-high pairs as well as low-high pairs in the W dual.

T,U,M=10000,10**8,10**6
@lru_cache(None)
def probcredit(a,numer,den):
    p=F(numer,den)
    x=1-p
    q=x*(1-x**a)-F(2,a+1)*(1-x**(a+1))
    return (U*q.numerator)//q.denominator
def ranktest(k):
    K,J=2*k-2,6*(2*k-2)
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
    neg=-10**17
    def upper(v,s,tar):
        if np.any(v[s==0]>0): return None
        best=np.full(K+1,neg,dtype=np.int64)
        np.maximum.at(best,s,v)
        ix=np.nonzero(best[1:]!=neg)[0]+1
        den=max(K*int(best[t])//int(t) for t in ix)
        if den<=tar: return den-tar
        dp=np.full(K+1,neg,dtype=np.int64)
        dp[0]=0
        for t in range(1,K+1):
            js=ix[ix<=t]
            if len(js): dp[t]=np.max(best[js]+dp[t-js])
        return int(dp[K])-tar

    def solve(D,g,full):
        idx=np.nonzero((d<=D) if g is None else ((d<=D)&(a<=g)))[0]
        ai,di,si=a[idx],d[idx],s[idx]
        fD=di==D
        fG=(ai==g) if g is not None else np.zeros(len(idx),dtype=bool)
        nd=D-2
        I,L=np.triu_indices(nd,0)
        pair=np.where(I==L,0,(u[I+3]+1-u[L+3])**2)
        zero=np.zeros_like(pair)
        # Default charge for the number t of nondirect tree edges is
        # C=sum(c-a)/2. A separate variable theta can instead charge
        # sum 1/(a+1)-1 for any chosen fraction of all the star weights.
        base=U+(c[idx]-ai)*(U//2)-twiceR[idx]
        tshift=(U+ai)//(ai+1)-(c[idx]-ai)*(U//2)
        stars=[2*U-U*wJ[idx]//J-twiceR[idx]]
        constants=[1]
        rebate=[zero]
        names=["component"]
        if g is not None:
            stars.append(base)
            constants.append(max(0,g-2))
            rebate.append(zero)
            names.append("max")
        for nn,dd in ((1,4),(1,3),(1,2)):
            qtab=np.array([probcredit(i,nn,dd) for i in range(int(ai.max())+1)])
            stars.append(base-qtab[ai])
            constants.append(0); rebate.append(zero); names.append(("p",nn,dd))
        if full:
            for j in range(4,D+1):
                hh=(I+3>=j)
                lh=(I+3<j)&(L+3>=j)
                credit=(U//(I+3))*lh+(2*U//(I+4)+2*U//(L+4))*hh
                stars.append(base+2*U*(di>=j))
                constants.append(0); rebate.append(credit); names.append(("cut",j))
        ns=len(stars)
        la,al,th,den,fd,fg=nd,nd+1,nd+1+ns,nd+2+ns,nd+3+ns,nd+4+ns
        n=len(idx)
        A=np.zeros((n+len(I)+2,fg+1))
        rhs=np.zeros(len(A))
        r=np.arange(n)
        A[r,di-3]=ai
        A[r,la]=hJ[idx]/J
        for j,st in enumerate(stars): A[r,al+j]=(st-non[idx])/U
        A[r,th]=tshift/U
        A[r,den]=-si
        A[r,fd]=-fD.astype(float)
        A[r,fg]=-fG.astype(float)
        rhs[r]=-non[idx]/U-np.where(si==0,0.00002,0)
        r=np.arange(n,n+len(I))
        A[r,I]=-1
        A[r,L]-=1
        for j,credit in enumerate(rebate): A[r,al+j]=-credit/U
        rhs[r]=-pair/U
        A[-2,la:th]=1
        rhs[-2]=1
        A[-1,th]=1
        A[-1,al+1:th]=-1
        obj=np.zeros(fg+1)
        obj[la]=D-k
        obj[al:th]=[D-x for x in constants]
        obj[th:]=[-1,K,1,1]
        sol=linprog(obj,A_ub=A,b_ub=rhs,bounds=[(None,None)]*nd+
                    [(0,1)]*(2+ns)+[(None,None),(None,0),
                    (None,0) if g is not None else (0,0)],method="highs")
        if not sol.success: return None,sol.message
        coef=[max(0,min(M,round(M*x))) for x in sol.x[la:th]]
        while sum(coef)>M: coef[coef.index(max(coef))]-=1
        lam,*alpha=coef
        theta=max(0,min(sum(alpha[1:]),round(M*sol.x[th])))
        discounted=pair-sum(w*credit for w,credit in zip(alpha,rebate))//M
        z=np.rint(U*sol.x[:nd]).astype(np.int64)
        z+=max(0,(int(np.max(discounted-z[I]-z[L]))+1)//2)
        assert np.all(z[I]+z[L]>=discounted)
        nums=(M-sum(alpha))*non[idx]+theta*tshift
        for j,st in enumerate(stars): nums=nums+alpha[j]*st
        val=J*((nums+M-1)//M+ai*z[di-3])+(U//M)*lam*hJ[idx]
        offD=min(0,round(J*U*sol.x[fd]))
        offG=min(0,round(J*U*sol.x[fg]))
        val=val-offD*fD-offG*fG
        tar=J*(U//M)*((M-sum(coef))*D+lam*k+theta+
                       sum(x*y for x,y in zip(alpha,constants)))-offD-offG
        bd=upper(val,si,tar)
        mix=(lam,[(name,w) for name,w in zip(names,alpha) if w],theta,list(map(int,z)))
        return (None if bd is None else F(bd,J*U)),mix

    counts=Counter()
    bad=[]
    hardest=None
    for D in range(3,top+1):
        m=(d<=D)&ends
        bd=upper(old[m],s[m],1000*J*(480*D+520*k))
        assert bd is not None
        if bd<=0: continue
        def close(g):
            nonlocal hardest
            for full in (False,True):
                v,mix=solve(D,g,full)
                if v is not None and v<=0:
                    counts[(g is not None,full)]+=1
                    if hardest is None or v>hardest[0]: hardest=(v,D,g,mix)
                    return True,v,mix
            return False,v,mix
        if close(None)[0]: continue
        for g in range(D+1):
            closed,v,mix=close(g)
            if not closed: bad.append((D,g,str(v),mix))
    return counts,hardest,bad

start=monotonic()
for k in range(79,151):
    st,w,v=ranktest(k)
    print("rank",k,"closed (g fixed, threshold credits)",dict(st),"weakest",
          (str(w[0]),*w[1:]) if w else None,"unclosed",v[:3],flush=True)
    if v or monotonic()-start>200: break
```
