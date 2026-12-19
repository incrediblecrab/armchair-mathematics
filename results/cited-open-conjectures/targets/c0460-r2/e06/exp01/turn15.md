```python
from math import isqrt
from fractions import Fraction as F
from functools import lru_cache
from collections import Counter
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
import networkx as nx

# Retain the actual maximum direct star when summing over components.
# Write p for the number of direct components, B=sum_C (g_C-2)_+,
# and Z=sum_{a_i<=2} 1/(a_i+1). Then
#                  B-p >= (g-3)_+ - Z.
# Indeed each component of maximum degree <=2 charges at least 1
# to Z; all other components contribute g_C-3 >= 0 to B-p, and
# one contributes g-3 if g>=3. Unlike p<=sum 1/(a_i+1), this does
# not charge every vertex in a large component for one connector.
checked=0
for G in nx.graph_atlas_g():
    if not len(G): continue
    aa=dict(G.degree())
    maxima=[max(aa[v] for v in C) for C in nx.connected_components(G)]
    lhs=sum(max(x-2,0)-1 for x in maxima)
    rhs=max(max(maxima)-3,0)-sum(F(1,x+1) for x in aa.values() if x<=2)
    assert lhs>=rhs
    checked+=1
print("component inequality checked on",checked,"nonempty atlas graphs",flush=True)

T,U,M=10000,10**8,10**6
@lru_cache(None)
def prob(a,n,d):
    x=1-F(n,d)
    q=x*(1-x**a)-F(2,a+1)*(1-x**(a+1))
    return U*q.numerator//q.denominator

def ranktest(k):
    K,J=2*k-2,6*(2*k-2)
    top=K+3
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
    hJ=J*(a-2*b)//2-wJ
    non=(c-a)*(u[2]+1-u[d])**2+b*(T-u[d])**2
    B=(c*(ou[2]+1-ou[d])**2+b*(1000-ou[d])**2+999)//1000
    old=1000*(J*(B-a*p[d])+520*hJ)
    r2=a*(U//d)+2*((c-a)*lo[2*d]+b*lo[d])
    ends=(a<=3)|(a==c)

    def upper(v,s,tar):
        if np.any(v[s==0]>0): return None
        neg=-10**17
        best=np.full(K+1,neg,dtype=np.int64)
        np.maximum.at(best,s,v)
        ix=np.flatnonzero(best[1:]!=neg)+1
        den=max(K*int(best[t])//int(t) for t in ix)
        if den<=tar: return den-tar
        dp=np.full(K+1,neg,dtype=np.int64); dp[0]=0
        for t in range(1,K+1):
            js=ix[ix<=t]
            if len(js): dp[t]=np.max(best[js]+dp[t-js])
        return int(dp[K])-tar

    def solve(D,g,full):
        ix=np.flatnonzero((d<=D) if g is None else ((d<=D)&(a<=g)))
        ai,di,si,bi,ci=a[ix],d[ix],s[ix],b[ix],c[ix]
        fD=di==D
        fG=(ai==g) if g is not None else np.zeros(len(ix),dtype=bool)
        nd=D-2
        I,L=np.triu_indices(nd,0)
        pair=np.where(I==L,0,(u[I+3]+1-u[L+3])**2)
        zero=np.zeros_like(pair)
        cols,credits,cs,names=[],[],[],[]
        def add(col,cr,ct,name):
            cols.append(col);credits.append(cr);cs.append(ct);names.append(name)
        h=non[ix]
        pinv=(U+ai)//(ai+1)
        cap=(ci-ai)*(U//2)
        capstar=U+cap-r2[ix]
        sizestar=U+pinv-r2[ix]
        add(h+(U*hJ[ix]+J-1)//J,zero,k,"component H")
        add(2*U-U*wJ[ix]//J-r2[ix],zero,1,"component radius")
        if g is not None:
            v=max(0,g-2)
            add(capstar,zero,v,"max star C")
            add(sizestar,zero,v+1,"max star p")
            Z=pinv*(ai<=2)
            excess=max(0,g-3)
            # h-1-B+p bounds the doubled-radius endpoint charge;
            # k-e+h+tails+B-p lower bounds H.
            add(U+Z-r2[ix],zero,1+excess,"actual component max / radius")
            add(h+U*(ai-2-2*bi)//2+Z,zero,k+excess,"actual component max / H")
        def family(v,cr,name):
            add(capstar+v,cr,0,(name,"radius C"))
            add(sizestar+v,cr,1,(name,"radius p"))
            add(h+v,cr,2,(name,"leaf H"))
            add(h-bi*U+v,cr,0,(name,"tail H"))
            add(h+U*(ai-2-2*bi)//2+pinv+v,cr,k,(name,"protected H"))
        for n,dd in ((1,4),(1,3),(1,2)):
            q=np.array([prob(x,n,dd) for x in range(int(ai.max())+1)])
            family(-q[ai],zero,("p",n,dd))
        if full:
            for j in range(4,D+1):
                hh=(I+3>=j); lh=(I+3<j)&(L+3>=j)
                cr=(U//(I+3))*lh+(2*U//(I+4)+2*U//(L+4))*hh
                family(2*U*(di>=j),cr,("cut",j))
        V=np.column_stack(cols); C=np.column_stack(credits)
        cs=np.array(cs,dtype=np.int64)
        n,nw=V.shape
        sl=slice(nd,nd+nw)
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
                    [(0,1)]*nw+[(None,None),(None,0),
                    (None,0) if g is not None else (0,0)],method="highs")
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
        return (None if bd is None else F(bd,U)),(mix,list(map(int,z)))

    st=Counter(); bad=[]; hardest=None
    for D in range(3,top+1):
        m=(d<=D)&ends
        x=upper(old[m],s[m],1000*J*(480*D+520*k))
        assert x is not None
        if x<=0: continue
        def close(g):
            nonlocal hardest
            for full in (False,True):
                v,mix=solve(D,g,full)
                if v is not None and v<=0:
                    st[g is not None,full]+=1
                    if hardest is None or v>hardest[0]: hardest=v,D,g,mix
                    if (k,D,g)==(103,16,16):
                        print("previously unresolved bucket",str(v),mix,flush=True)
                    return True,v,mix
            return False,v,mix
        if close(None)[0]: continue
        for g in range(D+1):
            ok,v,mix=close(g)
            if not ok: bad.append((D,g,str(v),mix))
    return st,hardest,bad

start=monotonic()
for k in range(103,141):
    st,w,v=ranktest(k)
    print("rank",k,"closed (g fixed,thresholds)",dict(st),"weakest",
          (str(w[0]),w[1],w[2]) if w else None,"unclosed",v[:3],flush=True)
    if v or monotonic()-start>200: break
```
