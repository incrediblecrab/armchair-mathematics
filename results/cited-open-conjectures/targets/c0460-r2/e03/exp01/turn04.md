```python
from math import isqrt
from itertools import combinations_with_replacement
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog

# Use the SAME spanning tree both for omitted corridors and for a direct
# star. Its diameter path misses at least g-2 direct neighbors of the
# star center, in addition to the omitted pendant/corridor leaves.
# Here g is maximum degree in the simple direct-corridor graph on
# branches and marked roots. Those neighbors are never among the leaves
# already counted, even if they happen to be leaves of the spanning tree.
Q, E = 10**8, 100
lo = [0]+[isqrt(Q*Q//d) for d in range(1,E+4)]
hi = [z+int(d*z*z != Q*Q) if d else 0 for d,z in enumerate(lo)]
xl = [max(0,lo[2]-z) for z in hi]
xu = [max(0,hi[2]-z) for z in lo]
def up(n,d):
    return -((-n)//d)

# Cheap first pass, recording ALL inconclusive (rank,Delta) pairs.
aa,mm = np.array([(i*Q//100,j*Q//8) for i in range(101)
                   for j in range(17)],dtype=np.int64).T
def cost(d):
    return lo[d+1]-up(d*hi[2]*(hi[d]-lo[d+1]),Q)
def coarse(d,t):
    D = d+t
    b = up(d*xu[D]**2+(max((Q-lo[D])**2,xu[D]**2+(Q-lo[2])**2) if t else 0),Q)
    stub = up(aa*(d-1),2*(d+1))+up(xl[3]**2-2*xl[3]*xl[D],Q)
    return b+d*np.maximum(0,stub)-t*aa-(mm*(cost(d) if t else 0)//Q)
mark = 3*np.maximum(0,coarse(2,1))
dp = np.full((E+1,len(aa)),-10**15,dtype=np.int64)
dp[0]=0
todo={}
for D in range(3,E+4):
    opt=[]
    for d,t in ((D,0),(D-1,1)):
        w=d-2
        if not 1<=w<=E:
            continue
        z=coarse(d,t)
        opt.append((w,z))
        for e in range(w,E+1):
            np.maximum(dp[e],dp[e-w]+z,out=dp[e])
    for k in range(2,52):
        e=2*k-2
        caps=[dp[e-w]+z for w,z in opt if w<=e]
        if caps and (np.maximum.reduce(caps)+mark+3*mm//2-(Q-aa)*D-aa*k).min()>0:
            todo.setdefault(D,[]).append(k)
print("coarse leftovers by Delta (min rank,max rank,count):",
      {D:(min(ks),max(ks),len(ks)) for D,ks in todo.items()},flush=True)

@lru_cache(None)
def model(D,H,m,upper):
    J=2 if H==1 else 3
    span=2 if H==1 else 2+m
    types=[(d,t) for d in range(2,D+1) for t in (0,1)
           if d+t<=D and (d>=3 or t)]
    states=[]
    for i,(d,t) in enumerate(types):
        F=d+t
        cap=min(d,upper)
        for h in (range(1,H+1) if t else (0,)):
            extra=(Q-lo[F])**2 if h==1 else xu[F]**2+(Q-lo[2])**2 if h==2 else 0
            B=up(d*xu[F]**2+extra,Q)
            c=cost(d) if t else 0
            if h==2:
                c+=lo[2]-up((Q-lo[2])*hi[F],Q)
            states.append((i,d,t,F,h,cap,B,c))
    N=7+len(types)
    p=np.zeros(N)
    p[:2]=1
    rows,rhs=[p],[1.]
    pairs=[]
    for i,j in combinations_with_replacement(range(len(types)),2):
        d,t=types[i]
        e,v=types[j]
        a,b=min(d,upper),min(e,upper)
        disc=2*xl[d+t]*xl[e+v]//Q
        pairs.append((i,j,a,b,disc))
        p=np.zeros(N)
        p[0]=1-1/(a+1)-1/(b+1)
        p[7+i]-=1
        p[7+j]-=1
        rows.append(p)
        rhs.append(disc/Q)
    for i,d,t,F,h,cap,B,c in states:
        p=np.zeros(N)
        p[:6]=(-t,-h,-c/Q,int(h==H),2-d,-int(d==2))
        p[7+i]=cap
        rows.append(p)
        rhs.append(-B/Q)
        if F==D and d>=3:
            p=p.copy()
            p[6]=-1
            rows.append(p)
            rhs.append(-B/Q)
    bounds=[(0,1),(0,1),(0,None),(None,None) if H==2 and m==1 else (0,None),
            (None,None),(0,None),(None,None)]+[(0,None)]*len(types)
    return J,span,states,pairs,np.array(rows),np.array(rhs),bounds

def prices(D,H,m,lower,upper,k):
    J,span,states,pairs,A,b,bounds=model(D,H,m,upper)
    bonus=max(0,lower-2)
    obj=np.zeros(A.shape[1])
    obj[:7]=(D-k-bonus,span+1,H,-m,2*k-2,J,1)
    sol=linprog(obj,A_ub=A,b_ub=b,bounds=bounds,method="highs")
    assert sol.success,sol.message
    a,theta,mu,lam,_,_,_,*Y=[round(float(v)*Q) for v in sol.x]
    a=max(0,min(Q,a))
    theta=max(0,min(Q-a,theta))
    mu=max(0,mu)
    if H!=2 or m!=1:
        lam=max(0,lam)
    Y=[max(0,y) for y in Y]
    slack=max([0]+[a-a//(u+1)-a//(v+1)-disc-Y[i]-Y[j]
                   for i,j,u,v,disc in pairs])
    Y=[y+up(slack,2) for y in Y]
    # Rational certificate for every rank under these prices.
    opt={}
    forced=[]
    mark=0
    for i,d,t,F,h,cap,B,c in states:
        z=B+cap*Y[i]-a*t-theta*h-(mu*c//Q)+lam*int(h==H)
        if d==2:
            mark=max(mark,z)
        else:
            opt[d-2]=max(opt.get(d-2,z),z)
            if F==D:
                forced.append((d-2,z))
    p=[0]+[-10**30]*E
    for w,z in opt.items():
        for v in range(w,E+1):
            p[v]=max(p[v],p[v-w]+z)
    return {k:max([p[2*k-2-w]+z for w,z in forced if w<=2*k-2],default=-10**30)
            +J*mark-Q*D+a*(D-k-bonus)+theta*(span+1)+mu*H-lam*m
            for k in todo[D]}

bad=[]
worst=(-10**30,None)
ncase=0
for D,ks in todo.items():
    for H,m in ((1,1),(2,1),(2,2)):
        for lower,upper in ((0,4),(5,7),(8,D)):
            upper=min(upper,D)
            if lower>upper:
                continue
            cert=prices(D,H,m,lower,upper,max(ks))
            for k,z in cert.items():
                if z>0:
                    z=min(z,prices(D,H,m,lower,upper,k)[k])
                if z>0:
                    bad.append((k,D,H,m,lower,upper,z))
                if z>worst[0]:
                    worst=(z,(k,D,H,m,lower,upper))
                ncase+=1
print("refined rank/degree/height/direct-star cases:",ncase,
      "worst certified upper bound / 10^8 and case:",worst)
print("remaining cases:",len(bad),"first 30:",sorted(bad)[:30])
```
