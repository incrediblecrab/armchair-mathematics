```python
from math import isqrt
from fractions import Fraction
from collections import Counter
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# Couple the cost of the same direct f-factor to its star certificate.
# In a fixed g bucket choose 3<j<=g. Endpoints of final degree >=j are
# centers, including a maximum direct star center v. Assign each adjacent
# noncenter to one center, preferentially to v. Join v to all adjacent
# centers: this is still a forest and contains its full g-star. Extend
# it to the direct spanning forest and then to the endpoint tree.
# Any tree path contains <=2 assigned neighbors per center. Thus it misses
# at least sum_{low-high direct edges} 1/d_low - 2*number_of_centers
# endpoints, since a low endpoint has at most d_low incident direct edges.
# This is a linear rebate on the very edges used in W, not an assumption
# that a minimum-cost realization also maximizes the radius.

def test(k):
    K,J,T,U,M = 2*k-2,6*(2*k-2),10000,10**8,10**6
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

    def solve(D,g,packed):
        idx=np.nonzero((d<=D) if g is None else ((d<=D)&(a<=g)))[0]
        ai,di,si=a[idx],d[idx],s[idx]
        fD=di==D
        fG=(ai==g) if g is not None else np.zeros(len(idx),dtype=bool)
        nd=D-2
        I,L=np.triu_indices(nd,1)
        pair=(u[I+3]+1-u[L+3])**2
        zpair=np.zeros_like(pair)
        stars=[2*U-U*wJ[idx]//J-twiceR[idx]]
        constants=[1]
        rebate=[zpair]
        names=["component stars"]
        if g is not None:
            v=g-min(g,2)
            cap=U+(c[idx]-ai)*(U//2)-twiceR[idx]
            size=U+(U+ai)//(ai+1)-twiceR[idx]
            stars.extend([cap,size])
            constants.extend([v,v+1])
            rebate.extend([zpair,zpair])
            names.extend(["max star / corridors","max star / components"])
            if packed:
                for j in range(4,g+1):
                    centers=2*U*(di>=j)
                    credit=(U//(I+3))*((I+3<j)&(L+3>=j))
                    stars.extend([cap+centers,size+centers])
                    constants.extend([0,1])
                    rebate.extend([credit,credit])
                    names.extend([(j,"corridors"),(j,"components")])
        ns=len(stars)
        la,al,den,fd,fg=nd,nd+1,nd+1+ns,nd+2+ns,nd+3+ns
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
        for j,credit in enumerate(rebate): A[r,al+j]=-credit/U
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
        coef=[max(0,min(M,round(M*x))) for x in sol.x[la:den]]
        while sum(coef)>M: coef[coef.index(max(coef))]-=1
        lam,*alpha=coef
        discounted=pair-sum(w*credit for w,credit in zip(alpha,rebate))//M
        z=np.maximum(0,np.rint(U*sol.x[:nd]).astype(np.int64))
        if len(I):
            z+=max(0,(int(np.max(discounted-z[I]-z[L]))+1)//2)
            assert np.all(z[I]+z[L]>=discounted)
        nums=(M-sum(alpha))*non[idx]
        for j,st in enumerate(stars): nums=nums+alpha[j]*st
        val=J*((nums+M-1)//M+ai*z[di-3])+(U//M)*lam*hJ[idx]
        offD=min(0,round(J*U*sol.x[fd]))
        offG=min(0,round(J*U*sol.x[fg]))
        val=val-offD*fD-offG*fG
        tar=J*(U//M)*((M-sum(coef))*D+lam*k+
                       sum(x*y for x,y in zip(alpha,constants)))-offD-offG
        bd=upper(val,si,tar)
        mix=(lam,[(name,w) for name,w in zip(names,alpha) if w],list(map(int,z)))
        return (None if bd is None else Fraction(bd,J*U)),mix

    counts=Counter()
    bad=[]
    hardest=None
    for D in range(3,top+1):
        m=(d<=D)&ends
        bd=upper(old[m],s[m],1000*J*(480*D+520*k))
        assert bd is not None
        if bd<=0: continue
        v,_=solve(D,None,False)
        if v is not None and v<=0:
            counts["no split"]+=1
            continue
        counts["split D"]+=1
        for g in range(D+1):
            v,_=solve(D,g,False)
            if v is not None and v<=0:
                counts["ordinary forest"]+=1
                continue
            v,mix=solve(D,g,True)
            if v is not None and v<=0:
                counts["star-f-factor rebate"]+=1
                if hardest is None or v>hardest[0]: hardest=(v,D,g,mix)
            else: bad.append((D,g,str(v),mix))
    return counts,hardest,bad

start=monotonic()
for k in range(71,111):
    st,w,v=test(k)
    print("rank",k,dict(st),"weakest rebate certificate",
          (str(w[0]),*w[1:]) if w else None,"unclosed",v[:4],flush=True)
    if v or monotonic()-start>210: break
```
