```python
from math import isqrt
from fractions import Fraction as F
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog

# At rank 94 the only open buckets have Delta=g. Designate an actual
# maximum direct star: its center must be (Delta,0,Delta). Solve the
# residual f-factor after marking each other endpoint with t=0 or 1
# according to adjacency to the center. Exactly g distinct vertices
# have t=1. The cost and all cut rebates of those g edges are now fixed
# per marked row; only a-t incidences still require dual prices.
k,T,U,M = 94,10000,10**8,10**6
K,J = 2*k-2,6*(2*k-2)

@lru_cache(None)
def root(q,d):
    return isqrt(q*q//d)

def run(D):
    g=D
    nd=D-2
    ij=[(i,j) for i in range(3,D+1) for j in range(i,D+1)]
    pos={x:i for i,x in enumerate(ij)}
    pair=np.array([0 if i==j else (root(T,i)+1-root(T,j))**2 for i,j in ij],
                  dtype=np.int64)
    I,L=np.array(ij).T-3
    rows=[(c,b,a,t) for c in range(2,D+1) for b in (0,1) if 3<=c+b<=D
          for a in range(c+1) for t in range(min(1,a)+1)]
    center=len(rows)
    rows.append((D,0,g,0))
    c,b,a,t=np.array(rows,dtype=np.int64).T
    s,d=c-2,c+b
    wJ=np.where(a<3,J*a//(a+1),J+6*(a-3)*s)
    hJ=J*(a-2*b)//2-wJ
    non=np.array([(ci-ai)*(root(T,2)+1-root(T,ci+bi))**2+
                  bi*(T-root(T,ci+bi))**2 for ci,bi,ai,ti in rows],dtype=np.int64)
    r2=np.array([ai*(U//(ci+bi))+2*((ci-ai)*root(U,2*(ci+bi))+
                 bi*root(U,ci+bi)) for ci,bi,ai,ti in rows],dtype=np.int64)
    base=U+(c-a)*(U//2)-r2
    tshift=(U+a)//(a+1)-(c-a)*(U//2)
    stars=[2*U-U*wJ//J-r2,base]
    constants=[1,g-2]
    credit=[np.zeros_like(pair),np.zeros_like(pair)]
    names=["component","max-star"]

    for p in (F(1,4),F(1,3),F(1,2)):
        x=1-p
        def value(ai):
            q=x*(1-x**ai)-F(2,ai+1)*(1-x**(ai+1))
            return U*q.numerator//q.denominator
        stars.append(base-np.array([value(int(ai)) for ai in a]))
        constants.append(0); credit.append(np.zeros_like(pair)); names.append(str(p))
    for j in range(4,D+1):
        hh=I+3>=j
        lh=(I+3<j)&(L+3>=j)
        cr=(U//(I+3))*lh+(2*U//(I+4)+2*U//(L+4))*hh
        stars.append(base+2*U*(d>=j))
        constants.append(0); credit.append(cr); names.append(("cut",j))

    ns=len(stars)
    la,al,th,den,nbr=nd,nd+1,nd+1+ns,nd+2+ns,nd+3+ns
    n=center
    anchor=np.array([pos[int(x),D] for x in d])
    A=np.zeros((n+len(ij)+2,nbr+1))
    rhs=np.zeros(len(A))
    r=np.arange(n)
    A[r,d[:n]-3]=a[:n]-t[:n]
    A[r,la]=hJ[:n]/J
    for j,st in enumerate(stars):
        A[r,al+j]=(st[:n]-non[:n]-t[:n]*credit[j][anchor[:n]])/U
    A[r,th]=tshift[:n]/U
    A[r,den]=-s[:n]
    A[r,nbr]=-t[:n]
    rhs[r]=-(non[:n]+t[:n]*pair[anchor[:n]])/U-np.where((s[:n]==0)&(t[:n]==0),0.00002,0)
    r=np.arange(n,n+len(ij))
    A[r,I]=-1
    A[r,L]-=1
    for j,cr in enumerate(credit): A[r,al+j]=-cr/U
    rhs[r]=-pair/U
    A[-2,la:th]=1
    rhs[-2]=1
    A[-1,th]=1
    A[-1,al+1:th]=-1
    obj=np.zeros(nbr+1)
    obj[la]=D-k+hJ[center]/J
    obj[al:th]=[D-x+(st[center]-non[center])/U for x,st in zip(constants,stars)]
    obj[th:]=[tshift[center]/U-1,K-s[center],g]
    sol=linprog(obj,A_ub=A,b_ub=rhs,bounds=[(None,None)]*nd+
                [(0,1)]*(ns+2)+[(None,None)]*2,method="highs")
    assert sol.success,sol.message

    coef=[max(0,min(M,round(M*x))) for x in sol.x[la:th]]
    while sum(coef)>M: coef[coef.index(max(coef))]-=1
    lam,*alpha=coef
    theta=max(0,min(sum(alpha[1:]),round(M*sol.x[th])))
    discounted=pair-sum(w*cr for w,cr in zip(alpha,credit))//M
    z=np.rint(U*sol.x[:nd]).astype(np.int64)
    z+=max(0,(int(np.max(discounted-z[I]-z[L]))+1)//2)
    assert np.all(z[I]+z[L]>=discounted)
    nums=(M-sum(alpha))*non+theta*tshift
    for w,st in zip(alpha,stars): nums+=w*st
    val=J*((nums+M-1)//M)+(U//M)*lam*hJ
    val[:n]+=J*((a[:n]-t[:n])*z[d[:n]-3]+t[:n]*discounted[anchor[:n]])
    target=J*(U//M)*((M-sum(coef))*D+lam*k+theta+
                      sum(x*y for x,y in zip(alpha,constants)))
    budget=K-int(s[center])
    # Exact unbounded integer knapsack (excess, neighbor count).
    # In particular no endpoint can discharge two center incidences.
    best=[{},{}]
    for i in range(n):
        S,V,G=int(s[i]),int(val[i]),int(t[i])
        if G==0 and S==0:
            assert V<=0
            continue
        if S not in best[G] or V>best[G][S][0]:
            best[G][S]=(V,rows[i])
    neg=-10**30
    dp=[[neg]*(budget+1) for _ in range(g+1)]
    parent={}
    dp[0][0]=0
    for G in range(g+1):
        for S in range(budget+1):
            for flag in (0,1):
                if flag>G: continue
                for cost,(v,row) in best[flag].items():
                    if cost>S: continue
                    prev=dp[G-flag][S-cost]
                    if prev!=neg and prev+v>dp[G][S]:
                        dp[G][S]=prev+v
                        parent[G,S]=(G-flag,S-cost,row)
    cert=F(dp[g][budget]+int(val[center])-int(target),J*U)
    from collections import Counter
    P=Counter()
    G,S=g,budget
    while (G,S)!=(0,0):
        G,S,row=parent[G,S]
        P[row]+=1
    print("rank",k,"Delta=g",D,"upper bound on 2*(rad-1-R)",str(cert),
          "closed",cert<=0,flush=True)
    print("lambda,star weights,theta,prices",lam,[(n,w) for n,w in zip(names,alpha) if w],
          theta,list(map(int,z)))
    print("maximizing relaxation rows (other than designated center)",sorted(P.items()),flush=True)
    return cert

results=[run(D) for D in (12,13)]
print("all remaining rank-94 buckets closed:",max(results)<=0)
```
