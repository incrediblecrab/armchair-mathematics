```python
from itertools import combinations_with_replacement
from math import isqrt
import numpy as np
from scipy.optimize import linprog

# Split the only unresolved case by the actual maximum direct degree g.
k, D, Q = 51, 6, 10**8
excess = 2*k-2
def up(a,b):
    return -((-a)//b)

lo = [0]+[isqrt(Q*Q//d) for d in range(1,D+1)]
hi = [0]+[lo[d]+int(d*lo[d]**2 != Q*Q) for d in range(1,D+1)]
types = [(d,t) for d in range(2,D+1) for t in (0,1)
         if d+t<=D and (d>=3 or t)]
N = 7+len(types)

def certify(lower,upper):
    bonus = max(0,lower-2)
    rows, rhs, states, pairs = [], [], [], []
    p = np.zeros(N)
    p[:2]=1
    rows.append(p)
    rhs.append(1)
    for i,(d,t) in enumerate(types):
        F,cap = d+t,min(upper,d)
        B = up(d*(hi[2]-lo[F])**2+t*(Q-lo[F])**2,Q)
        c = lo[F]-up(d*hi[2]*(hi[d]-lo[F]),Q) if t else 0
        states.append((i,d,t,F,cap,B,c))
        p = np.zeros(N)
        p[:6] = (-t,-t,-c/Q,t,2-d,-int(d==2))
        p[7+i]=cap
        rows.append(p)
        rhs.append(-B/Q)
        if F==D and d>=3:
            p=p.copy()
            p[6]=-1
            rows.append(p)
            rhs.append(-B/Q)
    for i,j in combinations_with_replacement(range(len(types)),2):
        d,t=types[i]
        e,v=types[j]
        b1,b2=min(upper,d)+1,min(upper,e)+1
        disc=2*(lo[2]-hi[d+t])*(lo[2]-hi[e+v])//Q
        pairs.append((i,j,b1,b2,disc))
        p=np.zeros(N)
        p[0]=1-1/b1-1/b2
        p[7+i]-=1
        p[7+j]-=1
        rows.append(p)
        rhs.append(disc/Q)
    obj=np.zeros(N)
    obj[:7]=(D-k-bonus,3,1,-1,excess,2,1)
    bounds=[(0,1),(0,1),(0,None),(0,None),(None,None),(0,None),(None,None)]
    sol=linprog(obj,A_ub=rows,b_ub=rhs,bounds=bounds+[(0,None)]*len(types),
                method="highs")
    assert sol.success,sol.message

    # Discard the numerical objective. Round, repair, and verify each price.
    a,theta,mu,lam,_,_,_,*Y=[round(float(x)*Q) for x in sol.x]
    a=max(0,min(Q,a))
    theta=max(0,min(Q-a,theta))
    mu,lam=max(0,mu),max(0,lam)
    Y=[max(0,x) for x in Y]
    slack=max([0]+[a-a//b1-a//b2-disc-Y[i]-Y[j]
                   for i,j,b1,b2,disc in pairs])
    Y=[x+up(slack,2) for x in Y]
    assert all(Y[i]+Y[j]+disc >= a-a//b1-a//b2 for i,j,b1,b2,disc in pairs)

    opt,forced,mark={},[],0
    for i,d,t,F,cap,B,c in states:
        z=B+cap*Y[i]-(a+theta)*t-mu*c//Q+lam*t
        if d==2:
            mark=max(mark,z)
        else:
            opt[d-2]=max(opt.get(d-2,z),z)
            if F==D:
                forced.append((d-2,z))
    dp=[0]+[None]*excess
    for w,z in opt.items():
        for e in range(w,excess+1):
            if dp[e-w] is not None:
                v=dp[e-w]+z
                dp[e]=v if dp[e] is None else max(dp[e],v)
    cap=max(dp[excess-w]+z for w,z in forced if dp[excess-w] is not None)
    ub=cap+2*mark-Q*D+a*(D-k-bonus)+3*theta+mu-lam
    print("g interval",(lower,upper),"exact upper bound numerator",ub,
          "denominator",Q,"integer prices",(a,theta,mu,lam,tuple(Y)))
    return ub

u=[certify(*interval) for interval in ((0,2),(3,3),(4,4))]
print("rank-51 leftover closed:",max(u)<=0)
```
