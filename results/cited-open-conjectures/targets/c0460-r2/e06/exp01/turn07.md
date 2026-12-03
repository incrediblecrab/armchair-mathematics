```python
from math import isqrt
from collections import Counter
from fractions import Fraction
from time import monotonic
import numpy as np
from scipy.optimize import linprog

def rank_test(k):
    K,J = 2*k-2,6*(2*k-2)
    top,T,U,F = K+3,10000,10**8,10**6
    def roots(q):
        return np.array([0]+[isqrt(q*q//d) for d in range(1,2*top+1)],dtype=np.int64)
    u,lo,old_u = roots(T),roots(U),roots(1000)
    y = np.maximum(0,old_u[2]-old_u-1)
    p = np.zeros_like(y)
    p[3]=13
    p[4:]=np.minimum(2*y[3]*y[4:]//1000-13,(2*y[4]*y[4:]-y[4]**2)//1000)
    end = slice(3,top+1)
    assert np.all(1000*(p[end,None]+p[None,end])<=2*y[end,None]*y[None,end])
    grid = np.array([(c,b,a) for c in range(2,K+3) for b in (0,1)
                     if c+b>=3 for a in range(c+1)],dtype=np.int64).T
    c,b,a=grid
    d,s=c+b,c-2
    wJ=np.where(a<3,J*a//(a+1),J+6*(a-3)*s)
    hJ=J*(a-2*b)//2-wJ
    non=(c-a)*(u[2]+1-u[d])**2+b*(T-u[d])**2
    B=(c*(old_u[2]+1-old_u[d])**2+b*(1000-old_u[d])**2+999)//1000
    old=1000*(J*(B-a*p[d])+520*hJ)
    twiceR=a*(U//d)+2*((c-a)*lo[2*d]+b*lo[d])
    ends=(a<=3)|(a==c)
    neg=-10**16

    def upper(v,s):
        if np.any(v[s==0]>0): return None
        M=np.full(K+1,neg,dtype=np.int64)
        np.maximum.at(M,s,v)
        ix=np.nonzero(M[1:]!=neg)[0]+1
        den=max(K*int(M[t])//int(t) for t in ix)
        return den,M,ix

    def certify_dp(v,s,tar):
        pack=upper(v,s)
        if pack is None: return None
        den,M,ix=pack
        if den<=tar: return den-tar
        dp=np.full(K+1,neg,dtype=np.int64)
        dp[0]=0
        for t in range(1,K+1):
            js=ix[ix<=t]
            if len(js): dp[t]=np.max(M[js]+dp[t-js])
        return int(dp[K])-tar

    def solve(D,g,level):
        # g=None: don't use the radius cuts or require a maximum direct
        # degree. Otherwise fix max(a)=g. Convex endpoint scores mean
        # the two ends of 3 <= a <= min(g,c) bound that entire interval.
        mask=(d<=D)&ends if g is None else (d<=D)&(a<=g)&(ends|(a==g))
        idx=np.nonzero(mask)[0]
        ai,di,si=a[idx],d[idx],s[idx]
        forcedD=di==D
        forcedG=ai==g if g is not None else np.zeros(len(idx),dtype=bool)
        if not np.any(forcedD) or (g is not None and not np.any(forcedG)):
            return Fraction(-1),None
        stars,constants=[],[]
        if g is not None:
            stars.append(3*U-twiceR[idx])
            constants.append(3*g-min(g,2))
            if level>=2:
                # The same star tree uses at most C=sum(c-a)/2 nondirect
                # edges. Each length-3 tree corridor also contributes 1/2
                # from its internal edge to R, cancelling its extra step
                # in the doubled radius bound. Consequently
                # 2(rad-1-R) <= min(2h+1-2g+min(g,2),
                # h+2-g+min(g,2)+C) - 2*Rlo.
                stars.extend([2*U-twiceR[idx],
                              U+(c[idx]-ai)*(U//2)-twiceR[idx]])
                constants.extend([2*g-min(g,2)-1,g-min(g,2)-2])
        nd,ns=D-2,len(stars)
        # Variables: direct defect prices, weight on component H, radius
        # weights, excess density, nonpositive forced-D and forced-g offsets.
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
        A[r,fd]=-forcedD.astype(float)
        A[r,fg]=-forcedG.astype(float)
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
            j=coef.index(max(coef)); coef[j]-=1
        lam,*alpha=coef
        nums=(F-sum(alpha))*non[idx]
        for j,st in enumerate(stars): nums=nums+alpha[j]*st
        v=J*((nums+F-1)//F+ai*z[di-3])+(U//F)*lam*hJ[idx]
        offD=min(0,round(J*U*sol.x[fd]))
        offG=min(0,round(J*U*sol.x[fg]))
        v=v-offD*forcedD-offG*forcedG
        tar=J*(U//F)*((F-sum(coef))*D+lam*k+
                       sum(x*y for x,y in zip(alpha,constants)))-offD-offG
        bd=certify_dp(v,si,tar)
        return (None if bd is None else Fraction(bd,J*U)),(lam,alpha)

    counts=Counter()
    bad=[]
    decisive=None
    for D in range(3,top+1):
        m=(d<=D)&ends
        bd=certify_dp(old[m],s[m],1000*J*(480*D+520*k))
        assert bd is not None
        if bd<=0: continue
        v,_=solve(D,None,0)
        if v is not None and v<=0:
            counts["price only, D buckets"]+=1
            continue
        counts["D buckets split"]+=1
        for g in range(D+1):
            for level in (1,2):
                v,mix=solve(D,g,level)
                if v is not None and v<=0:
                    counts["ordinary star" if level==1 else "corridor-adjusted star"]+=1
                    if decisive is None or v>decisive[0]:
                        decisive=(v,D,g,level,mix)
                    break
            else:
                bad.append((D,g,str(v),mix))
    return counts,decisive,bad

start=monotonic()
for k in range(67,121):
    st,w,v=rank_test(k)
    print("rank",k,dict(st),"weakest split certificate",
          (str(w[0]),*w[1:]) if w else None,"unclosed",v[:12],flush=True)
    if v or monotonic()-start>200: break
```

