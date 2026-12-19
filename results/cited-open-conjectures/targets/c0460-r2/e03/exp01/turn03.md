```python
from math import sqrt, isqrt
from itertools import combinations_with_replacement
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog

# Refine the same reduced-tail screen in the inconclusive degree range.
# In a core spanning tree containing a full core star, any path omits at
# least Delta_C-2 core vertices. A path in its tailed extension can use
# tails at only two roots. Thus failure also requires
# S > Delta_C + total_tail_length - sum_of_two_largest_tail_lengths.
Q = 10**8
lo = [0] + [isqrt(Q*Q//d) for d in range(1,104)]
hi = [z + int(d*z*z != Q*Q) if d else 0 for d,z in enumerate(lo)]
def up(a,b):
    return -((-a)//b)

@lru_cache(None)
def data(Delta,H,m):
    # H=1: at least one short tail. H=2: exactly one or at least two long tails.
    span = 2 if H == 1 else 2+m
    J = 2 if H == 1 else 3
    types = [(d,t) for d in range(2,Delta+1) for t in (0,1)
             if d+t<=Delta and (d>=3 or t)]
    states = []
    for i,(d,t) in enumerate(types):
        D = d+t
        xl, xu = lo[2]-hi[D], hi[2]-lo[D]
        for h in (range(1,H+1) if t else (0,)):
            defect = ((Q-lo[D])**2 if h==1 else
                      xu*xu+(Q-lo[2])**2 if h==2 else 0)
            B = up(d*xu*xu+defect,Q)
            cost = lo[D]-up(d*hi[2]*(hi[d]-lo[D]),Q) if t else 0
            if h==2:
                cost += lo[2]-up((Q-lo[2])*hi[D],Q)
            states.append((i,d,t,D,h,B,cost))
    N = 7+len(types)
    rows, rhs = [], []
    def row():
        return np.zeros(N)
    p = row()
    p[0]=p[1]=1
    rows.append(p)
    rhs.append(1)
    pairs=[]
    for i,j in combinations_with_replacement(range(len(types)),2):
        d,t=types[i]
        e,v=types[j]
        x=max(0,lo[2]-hi[d+t])
        y=max(0,lo[2]-hi[e+v])
        discount=2*x*y//Q
        pairs.append((i,j,d,e,discount))
        p=row()
        p[0]=1-1/(d+1)-1/(e+1)
        p[7+i]-=1
        p[7+j]-=1
        rows.append(p)
        rhs.append(discount/Q)
    for i,d,t,D,h,B,cost in states:
        p=row()
        p[:6]=(-t,-h,-cost/Q,int(h==H),-(d-2),-int(d==2))
        p[7+i]=d
        rows.append(p)
        rhs.append(-B/Q)
        if D==Delta and d>=3:
            p=p.copy()
            p[6]=-1
            rows.append(p)
            rhs.append(-B/Q)
    bounds=[(0,1),(0,1),(0,None),
            (None,None) if H==2 and m==1 else (0,None),
            (None,None),(0,None),(None,None)]+[(0,None)]*len(types)
    return span,J,states,pairs,np.array(rows),np.array(rhs),bounds

def certificate(k,Delta,H,m):
    span,J,states,pairs,A,b,bounds = data(Delta,H,m)
    e=2*k-2
    obj=np.zeros(A.shape[1])
    obj[:7]=(Delta-k,span+1,H,-m,e,J,1)
    sol=linprog(obj,A_ub=A,b_ub=b,bounds=bounds,method="highs")
    assert sol.success, (k,Delta,H,m,sol.message)
    # The LP only proposes weights. All decisions below use integers.
    a,theta,mu,lam,_,_,_,*Y = [round(float(z)*Q) for z in sol.x]
    a=max(0,min(Q,a))
    theta=max(0,min(Q-a,theta))
    mu=max(0,mu)
    if H!=2 or m!=1:
        lam=max(0,lam)
    Y=[max(0,y) for y in Y]
    slack=max([0]+[a-a//(d+1)-a//(f+1)-disc-Y[i]-Y[j]
                   for i,j,d,f,disc in pairs])
    Y=[y+up(slack,2) for y in Y]
    # Convexly combine the lower thresholds Delta, k-h_direct+f+t,
    # and Delta-1+total_tail_length-span. Pairwise direct-edge costs
    # are covered by Y at their endpoints. Failure requires sum(cost)<H.
    opt={}
    forced=[]
    mark=0
    for i,d,t,D,h,B,cost in states:
        z=B+d*Y[i]-a*t-theta*h-(mu*cost//Q)+lam*int(h==H)
        if d==2:
            mark=max(mark,z)
        else:
            opt[d-2]=max(opt.get(d-2,z),z)
            if D==Delta:
                forced.append((d-2,z))
    dp=[0]+[-10**30]*e
    for w,z in opt.items():
        for u in range(w,e+1):
            dp[u]=max(dp[u],dp[u-w]+z)
    cap=max(dp[e-w]+z for w,z in forced if w<=e)
    return cap+J*mark-Q*Delta+a*(Delta-k)+theta*(span+1)+mu*H-lam*m

for k in range(36,52):
    results=[(certificate(k,D,H,m),D,H,m) for D in range(4,22)
             for H,m in ((1,1),(2,1),(2,2))]
    unresolved=sorted({D for z,D,H,m in results if z>0})
    print("rank",k,"unresolved Delta in 4..21:",unresolved,
          "worst integer upper bound / 10^8, Delta, max height, multiplicity case:",
          max(results),flush=True)
```
