```python
from math import isqrt
from fractions import Fraction as F
from collections import Counter
from functools import lru_cache
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

# Keep the direct-star forest, but attach nondirect neighbors before
# extending to a spanning tree. Each corridor interior adjacent to an
# endpoint chooses one adjacent endpoint uniformly; each first tail vertex
# chooses its root. They are new leaves of the partial forest. At endpoint
# i this adds, in expectation, at least t_i=(c_i-a_i)/2+b_i edges.
#
# For a center set B the previous forest has sum_{i in B}(deg_F(i)-2)
# >= q(B) = attached_noncenters - 2*components(B). Outside B, convexity
# gives expected branching >= (t_i-2)_+. Hence
# H >= 2 + q(B) + sum_B t_i + sum_{outside B}(t_i-2)_+.
# This works for the *same* direct realization whose W is being priced.
# For a threshold set containing a Delta vertex we also try assigning
# ALL its nondirect neighbors to it: this gives H >= 2+q(B)+Delta-g.

T,U,M=10000,10**8,10**6
@lru_cache(None)
def prob(a,n,d):
    x=1-F(n,d)
    q=x*(1-x**a)-F(2,a+1)*(1-x**(a+1))
    return U*q.numerator//q.denominator

def batch(kmin,kmax,deadline):
    K0,K=2*kmin-2,2*kmax-2
    J,top=6*K,K+3
    def roots(q):
        return np.array([0]+[isqrt(q*q//d) for d in range(1,2*top+1)],dtype=np.int64)
    u,lo,ou=roots(T),roots(U),roots(1000)
    y=np.maximum(0,ou[2]-ou-1)
    p=np.zeros_like(y); p[3]=13
    p[4:]=np.minimum(2*y[3]*y[4:]//1000-13,(2*y[4]*y[4:]-y[4:]**0*y[4]**2)//1000)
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
    def solve(D0,D,g0,g1,full):
        ix=np.flatnonzero((d<=D)&(a<=g1))
        ai,di,si,bi,ci=a[ix],d[ix],s[ix],b[ix],c[ix]
        fD=(di>=D0); fG=(ai>=g0)
        nd=D-2
        I,L=np.triu_indices(nd,0)
        pair=np.where(I==L,0,(u[I+3]+1-u[L+3])**2)
        zero=np.zeros_like(pair)
        cols,credits,cs,names=[],[],[],[]
        def add(col,cr,ct,name):
            cols.append(col);credits.append(cr);cs.append(ct);names.append(name)
        h=non[ix]; pinv=(U+ai)//(ai+1); cap=(ci-ai)*(U//2)
        capstar=U+cap-r2[ix]; sizestar=U+pinv-r2[ix]
        extra=cap+U*bi
        outside=np.maximum(0,extra-2*U)
        add(h+(U*hJ[ix]+J-1)//J,zero,1,"component H")
        add(2*U-U*wJ[ix]//J-r2[ix],zero,1,"component radius")
        add(capstar,zero,max(0,g0-2),"maximum star C")
        add(sizestar,zero,1+max(0,g0-2),"maximum star p")
        Z=pinv*(ai<=2); ex=max(0,g0-3)
        add(U+Z-r2[ix],zero,1+ex,"component maximum radius")
        add(h+(U//2)*(ai-2-2*bi-si)+Z,zero,1+ex,"component maximum H")
        add(h-outside,zero,2,"nondirect stars")
        for nn,dd in ((1,4),(1,3),(1,2)):
            q=np.array([prob(x,nn,dd) for x in range(g1+1)],dtype=np.int64)[ai]
            add(capstar-q,zero,0,("random radius",nn,dd))
            add(sizestar-q,zero,1,("random radius p",nn,dd))
            add(h-q-(nn*extra+(dd-nn)*outside)//dd,zero,2,("extended random leaves",nn,dd))
            add(h+(U//2)*(ai-2-2*bi-si)+pinv-q,zero,1,("random protected",nn,dd))
        if full:
            li=np.maximum(1,np.minimum(I+3,g1))
            lj=np.maximum(1,np.minimum(L+3,g1))
            for j in range(4,D+1):
                hi=di>=j
                hh=(I+3>=j); lh=(I+3<j)&(L+3>=j)
                cr=(U//li)*lh+(2*U//(li+1)+2*U//(lj+1))*hh
                v=2*U*hi
                add(capstar+v,cr,0,("cut radius C",j))
                add(sizestar+v,cr,1,("cut radius p",j))
                add(h+v-np.where(hi,extra,outside),cr,2,("extended cut leaves",j))
                if D0>=j and D0>g1:
                    add(h+v,cr,2+D0-g1,("full star at Delta",j))
                add(h-bi*U+v,cr,0,("cut tails",j))
                add(h+(U//2)*(ai-2-2*bi-si)+pinv+v,cr,1,("cut protected",j))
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
        obj=np.zeros(fg+1); obj[sl]=D0-cs; obj[den:]=[K,1,1]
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
        tar=(U//M)*((M-int(coef.sum()))*D0+int(cs@coef))-offD-offG
        bd=upper(v,si,tar)
        mix=[(name,int(w)) for name,w in zip(names,coef) if w]
        return (None if bd is None else F(bd,U)),(mix,list(map(int,z)),offD,offG)

    stats=Counter(); bad=[]; hardest=None
    def close(dl,dr,gl,gr):
        nonlocal hardest
        if monotonic()>deadline: raise TimeoutError
        if gl>dr: return
        gr=min(gr,dr)
        for full in (False,True):
            v,mix=solve(dl,dr,gl,gr,full)
            if v is not None and v<=0:
                stats[full]+=1
                if hardest is None or v>hardest[0]: hardest=v,(dl,dr),(gl,gr),mix
                return
        if gl==gr and dl==dr:
            bad.append((dl,gl,str(v),mix))
            return
        if dr-dl>=2 and (gr-gl<7 or dr-dl>=gr-gl):
            dm=(dl+dr)//2
            close(dl,dm,gl,gr); close(dm+1,dr,gl,gr)
        elif gl<gr:
            gm=(gl+gr)//2
            close(dl,dr,gl,gm); close(dl,dr,gm+1,gr)
        else:
            close(dl,dl,gl,gr);close(dr,dr,gl,gr)
    # Check the formerly open singleton explicitly for comparison.
    if kmin<=160<=kmax:
        v,mix=solve(25,25,9,9,True)
        print("previous (25,9) bucket",str(v),mix,flush=True)
    for i in range(0,len(oldlive),4):
        ds=oldlive[i:i+4]
        try: close(ds[0],ds[-1],0,ds[-1])
        except TimeoutError:
            print("time limit; finished old-live Delta below",ds[0],flush=True)
            return False
        if bad: break
    print("ranks",kmin,kmax,"old-live Delta range/count",
          (oldlive[0],oldlive[-1],len(oldlive)) if oldlive else None,
          "closed leaf counts",dict(stats),"weakest certificate",
          (str(hardest[0]),hardest[1],hardest[2]) if hardest else None,
          "first unresolved",bad[:2],flush=True)
    return not bad

start=monotonic()
for left,right in ((133,160),(161,192),(193,224),(225,256)):
    if not batch(left,right,start+225): break
    print("completed",left,right,"seconds",round(monotonic()-start,2),flush=True)
```
