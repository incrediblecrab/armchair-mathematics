```python
from fractions import Fraction as F
from math import isqrt, sqrt
from collections import Counter
from itertools import combinations
from functools import cmp_to_key
from pysat.solvers import Glucose4

def profiles(n, r):
    # Work in Q[R], R^2=n/r. Only midpoints of open cells are needed
    # because a feasible q satisfies finitely many strict inequalities.
    T = F(n,r)
    def sign(x,y):  # sign(x+yR)
        if x*y >= 0:
            return (x+y > 0) - (x+y < 0)
        t = x*x-y*y*T
        return ((t>0)-(t<0)) * (1 if x>0 else -1)
    def cmp(p,q):
        return sign(p[0]-q[0],p[1]-q[1])
    # A nonmonotone function has a sensitive edge with 1 at its lower
    # endpoint and 0 at its upper endpoint, hence 1/R < q < R.
    # A monotone one is feasible at q=1 whenever feasible at all.
    lo, hi = (0,1/T), (0,F(1))
    cuts = [lo,hi]
    for a in range(n+1):
        for b in range(1,n-a+1):
            if a*a >= T: continue
            p = (F(-a,b), F(1,b))  # (R-a)/b
            v = b/(T-a*a)
            for z in [p,(a*v,v)]:  # also b/(R-a)
                if cmp(lo,z)<0 and cmp(z,hi)<0: cuts.append(z)
    cuts.sort(key=cmp_to_key(cmp))
    res = set()
    for p,z in zip(cuts,cuts[1:]):
        if not cmp(p,z): continue
        x,y = (F(p[0]+z[0])/2,F(p[1]+z[1])/2)
        lim0,lim1 = [],[]
        for b in range(n+1):
            lim0.append(max((a for a in range(n-b+1) if sign(a+b*x,b*y-1)<0),default=-1))
            lim1.append(max((a for a in range(n-b+1) if sign(a+b*x-T*y,b*y-x)<0),default=-1))
        res.add(tuple(lim0+lim1))
    return sorted(p for p in res if not any(all(i<=j for i,j in zip(p,z)) for z in res if p!=z))

def necklaces(n):
    M=(1<<n)-1
    ids=[-1]*(M+1)
    reps=[]
    for x in range(M+1):
        if ids[x]>=0: continue
        j=len(reps)
        reps.append(x)
        y=x
        while ids[y]<0:
            ids[y]=j
            y=((y<<1)&M)|(y>>(n-1))
    adj=[]
    for x in reps:
        adj.append(tuple((ids[x^(1<<i)],(x>>i)&1) for i in range(n)))
    return ids,reps,adj

def sat(n,reps,adj,D,force,r,solver):
    # Lazy forbidden stars. Drop neighbors greedily while the partial
    # star still violates the same directional budget.
    ass=[force+1]+[-j-1 for j,x in enumerate(reps) if x.bit_count()<r]
    while solver.solve(assumptions=ass):
        m=[l>0 for l in solver.get_model()[:len(reps)]]
        count=0
        for j in range(len(reps)):
            v=m[j]
            flips=Counter((k,h) for k,h in adj[j] if m[k]!=v)
            a=sum(c for (k,h),c in flips.items() if not h)
            b=sum(c for (k,h),c in flips.items() if h)
            d=v*(n+1)
            if a<=D[d+b]: continue
            keep=[]
            for (k,h),c in sorted(flips.items(),key=lambda z:z[1]):
                aa=a-(not h)*c
                bb=b-h*c
                if aa>D[d+bb]:
                    a,b=aa,bb
                else:
                    keep.append(k)
            clause=[j+1]+[-k-1 for k in set(keep)]
            solver.add_clause([-l for l in clause] if v else clause)
            count+=1
        if not count: return [x for x,v in zip(reps,m) if v]
    return None

for n in range(9,14):
    r=2
    Ps=profiles(n,r)
    ids,reps,adj=necklaces(n)
    pairs=[j for j,x in enumerate(reps) if x.bit_count()==r]
    cases=0
    for D in Ps:
        with Glucose4() as S:
            S.add_clause([len(reps),-len(reps)])
            for j in pairs:
                hit=sat(n,reps,adj,D,j,r,S)
                cases+=1
                if hit is not None:
                    print("HIT",n,reps[j],D,hit,flush=True)
                    raise SystemExit
    print("cyclic",n,"necklaces",len(reps),"maximal profiles",len(Ps),
          "UNSAT cases",cases,flush=True)
```
