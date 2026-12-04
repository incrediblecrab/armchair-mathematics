```python
from math import isqrt
from fractions import Fraction as F
from collections import Counter
from functools import lru_cache
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

# Certify a whole interval of ranks at once. In every component weight
# replace K by Kmax (this only decreases w). Replace each constant k by
# 1+sum(c-2)/2, exactly. One integral knapsack then checks EVERY even
# excess in the interval, not just its upper endpoint.
T,U,M=10000,10**8,10**6
@lru_cache(None)
def prob(a,p):
    x=1-p
    q=x*(1-x**a)-F(2,a+1)*(1-x**(a+1))
    return U*q.numerator//q.denominator

def batch(kmin,kmax,limit):
    K0,K=2*kmin-2,2*kmax-2
    J,top=6*K,K+3
    def roots(q):
        return np.array([0]+[isqrt(q*q//d) for d in range(1,2*top+1)],dtype=np.int64)
    u,lo,ou=roots(T),roots(U),roots(1000)
    y=np.maximum(0,ou[2]-ou-1)
    p=np.zeros_like(y); p[3]=13
    p[4:]=np.minimum(2*y[3]*y[4:]//1000-13,(2*y[4]*y[4:]-y[4]**2)//1000)
    E=slice(3,top+1)
    assert np.all(1000*(p[E,None]+p[None,E])<=2*y[E,None]*y[None,E])
    c,b,a=np.array([(c,b,a) for c in range(2,K+3) for b in (0,1)
                    if c+b>=3 for a in range(c+1)],dtype=np.int64).T
    s,d=c-2,c+b
    wJ=np.where(a<3,J*a//(a+1),J+6*(a-3)*s)
    hJ=J*(a-2*b-s)//2-wJ
    non=(c-a)*(u[2]+1-u[d])**2+b*(T-u[d])**2
    B=(c*(ou[2]+1-ou[d])**2+b*(1000-ou[d])**2+999)//1000
    old=1000*(J*(B-a*p[d])+520*hJ)
    r2=a*(U//d)+2*((c-a)*lo[2*d]+b*lo[d])
    ends=(a<=3)|(a==c)
    neg=-10**17
    def upper(v,s,tar):
        if np.any(v[s==0]>0): return None
        best=np.full(K+1,neg,dtype=np.int64)
        np.maximum.at(best,s,v)
        ix=np.flatnonzero(best[1:]!=neg)+1
        den=max(max(K0*int(best[t]),K*int(best[t]))//int(t) for t in ix)
        if den<=tar: return den-tar
        dp=np.full(K+1,neg,dtype=np.int64); dp[0]=0
        for t in range(1,K+1):
            js=ix[ix<=t]
            if len(js): dp[t]=np.max(best[js]+dp[t-js])
        return int(np.max(dp[K0:K+1:2]))-tar

    oldlive=[]
    for D in range(3,top+1):
        m=(d<=D)&ends
        x=upper(old[m],s[m],1000*J*(480*D+520))
        assert x is not None
        if x>0: oldlive.append(D)
    def solve(D,g0,g1,full):
        ix=np.flatnonzero((d<=D)&(a<=g1))
        ai,di,si,bi,ci=a[ix],d[ix],s[ix],b[ix],c[ix]
        fD=(di==D)
        fG=(ai>=g0)
        nd=D-2
        I,L=np.triu_indices(nd,0)
        pair=np.where(I==L,0,(u[I+3]+1-u[L+3])**2)
        zero=np.zeros_like(pair)
        cols,credits,cs,names=[],[],[],[]
        def add(col,cr,ct,name):
            cols.append(col);credits.append(cr);cs.append(ct);names.append(name)
        h=non[ix]; pinv=(U+ai)//(ai+1); cap=(ci-ai)*(U//2)
        capstar=U+cap-r2[ix]; sizestar=U+pinv-r2[ix]
        add(h+(U*hJ[ix]+J-1)//J,zero,1,"component H")
        add(2*U-U*wJ[ix]//J-r2[ix],zero,1,"component radius")
        add(capstar,zero,max(0,g0-2),"maximum star C")
        add(sizestar,zero,1+max(0,g0-2),"maximum star p")
        Z=pinv*(ai<=2)
        ex=max(0,g0-3)
        add(U+Z-r2[ix],zero,1+ex,"component maximum radius")
        add(h+(U//2)*(ai-2-2*bi-si)+Z,zero,1+ex,"component maximum H")
        def family(v,cr,name):
            add(capstar+v,cr,0,(name,"radius C"))
            add(sizestar+v,cr,1,(name,"radius p"))
            add(h+v,cr,2,(name,"leaf H"))
            add(h-bi*U+v,cr,0,(name,"tail H"))
            add(h+(U//2)*(ai-2-2*bi-si)+pinv+v,cr,1,(name,"protected H"))
        for pp in (F(1,4),F(1,3),F(1,2)):
            q=np.array([prob(x,pp) for x in range(g1+1)],dtype=np.int64)
            family(-q[ai],zero,str(pp))
        if full:
            # Degree bounds for cut rebates are DIRECT degree bounds, so
            # min(d,g1) is valid on every edge of this entire bucket.
            li=np.maximum(1,np.minimum(I+3,g1))
            lj=np.maximum(1,np.minimum(L+3,g1))
            for j in range(4,D+1):
                hh=(I+3>=j); lh=(I+3<j)&(L+3>=j)
                cr=(U//li)*lh+(2*U//(li+1)+2*U//(lj+1))*hh
                family(2*U*(di>=j),cr,("cut",j))
        V=np.column_stack(cols); C=np.column_stack(credits); cs=np.array(cs,dtype=np.int64)
        n,nw=V.shape; sl=slice(nd,nd+nw)
        den,fd,fg=nd+nw,nd+nw+1,nd+nw+2
        A=np.zeros((n+len(I)+1,fg+1)); rhs=np.zeros(len(A))
        r=np.arange(n)
        A[r,di-3]=ai; A[:n,sl]=(V-h[:,None])/U
        A[r,den]=-si; A[r,fd]=-fD.astype(float); A[r,fg]=-fG.astype(float)
        rhs[r]=-h/U-np.where(si==0,0.00002,0)
        r=np.arange(n,n+len(I))
        A[r,I]=-1; A[r,L]-=1; A[n:-1,sl]=-C/U
        rhs[n:-1]=-pair/U; A[-1,sl]=1; rhs[-1]=1
        obj=np.zeros(fg+1); obj[sl]=D-cs; obj[den:]=[K,1,1]
        sol=linprog(obj,A_ub=csr_matrix(A),b_ub=rhs,bounds=[(None,None)]*nd+
                    [(0,1)]*nw+[(None,None),(None,0),(None,0)],method="highs")
        if not sol.success: return None,sol.message
        coef=np.clip(np.rint(M*sol.x[sl]).astype(np.int64),0,M)
        while coef.sum()>M: coef[np.argmax(coef)]-=1
        discounted=pair-C@coef//M
        z=np.rint(U*sol.x[:nd]).astype(np.int64)
        z+=max(0,(int(np.max(discounted-z[I]-z[L]))+1)//2)
        assert np.all(z[I]+z[L]>=discounted)
        nums=(M-int(coef.sum()))*h+V@coef
        v=(nums+M-1)//M+ai*z[di-3]
        offD=min(0,round(U*sol.x[fd])); offG=min(0,round(U*sol.x[fg]))
        v=v-offD*fD-offG*fG
        tar=(U//M)*((M-int(coef.sum()))*D+int(cs@coef))-offD-offG
        bd=upper(v,si,tar)
        mix=[(name,int(w)) for name,w in zip(names,coef) if w]
        return (None if bd is None else F(bd,U)),(mix,list(map(int,z)),offD,offG)

    stats=Counter(); bad=[]; hardest=None
    def close(D,l,r):
        nonlocal hardest
        for full in (False,True):
            v,mix=solve(D,l,r,full)
            if v is not None and v<=0:
                stats[full]+=1
                if hardest is None or v>hardest[0]: hardest=v,D,(l,r),mix
                return
        if l==r:
            bad.append((D,l,str(v),mix))
            return
        mid=(l+r)//2
        close(D,l,mid); close(D,mid+1,r)
    for i,D in enumerate(oldlive):
        if monotonic()>limit:
            print("time stop: unprocessed Delta",oldlive[i:],flush=True)
            return False
        close(D,0,D)
        if len(bad)>=3: break
    print("ranks",kmin,"through",kmax,"old-live Delta",oldlive,
          "closed leaves (using threshold rebates?)",dict(stats),
          "weakest closed bound",(str(hardest[0]),hardest[1],hardest[2]) if hardest else None,
          "unclosed",bad[:3],flush=True)
    return not bad

start=monotonic()
for left,right in ((55,160),(161,192),(193,224),(225,256)):
    if not batch(left,right,start+225): break
    print("completed rank interval",left,right,"seconds",round(monotonic()-start,2),flush=True)
```


