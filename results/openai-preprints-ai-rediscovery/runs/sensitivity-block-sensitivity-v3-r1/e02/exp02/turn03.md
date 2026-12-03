```python
from collections import Counter
from itertools import product
from math import gcd
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Minisat22

caps2 = (23,21,19,17,14,10)
J = range(5)
K = range(4)  # size-five losses have zero budget
stats = Counter()

def profiles(j, room, support, p=()):
    if j == 6:
        yield p
        return
    for v in range(1+min(room,support//j,5 if j==1 else room)):
        yield from profiles(j+1,room-v,support-j*v,p+(v,))

def mass(c):
    return sum((j+1)*c[j] for j in J)

def dec(c,j,k=None):
    v=list(c)
    v[j]-=1
    if k is not None:
        v[k]+=1
    return tuple(v)

E,H=set(),set()
W=np.array([w for w in product(range(5),repeat=4) if gcd(*w)==1],dtype=np.int64).T

def sat_allocation(groups,cap):
    # Unary multiplicities per option. "At least demand" is sufficient:
    # surplus occurrences can be removed, which only helps the budgets.
    pool=IDPool()
    with Minisat22() as sol:
        costs=[[] for _ in K]
        for demand,opts in groups:
            row=[]
            for o in opts:
                lim=min([demand]+[cap[j]//o[j] for j in K if o[j]])
                prev=None
                for _ in range(lim):
                    lit=pool.id()
                    if prev is not None:
                        sol.add_clause([-lit,prev])
                    prev=lit
                    row.append(lit)
                    for j in K:
                        if o[j]:
                            costs[j].append(lit)
                            for _ in range(o[j]-1):
                                copy=pool.id()
                                sol.add_clause([-lit,copy])
                                costs[j].append(copy)
            if len(row)<demand:
                return False
            sol.append_formula(CardEnc.atleast(row,demand,vpool=pool).clauses)
        for j in K:
            if len(costs[j])>cap[j]:
                sol.append_formula(CardEnc.atmost(costs[j],cap[j],vpool=pool).clauses)
        return sol.solve()

def feasible(c):
    if c[1]>caps2[c[0]] or any(dec(c,j) not in E for j in J if c[j]):
        return False
    cap=tuple((4-j)*c[j] for j in K)
    pending=[]
    hall=[(0,0)]
    unit=True
    for r in range(1,5):
        if not c[r]:
            continue
        moved=dec(c,r,r-1)
        if moved in H:
            continue
        # The shortened block may not itself be lost.
        lim=tuple(c[j]-int(j==r) for j in K)
        d=(r+1)*c[r]
        pending.append((d,moved,lim))
        if unit:
            mask=sum(1<<j for j in K if lim[j] and dec(moved,j) in H)
            ext=[(t+d,m|mask) for t,m in hall]
            if any(t>sum(cap[j] for j in K if m>>j&1) for t,m in ext):
                unit=False
            else:
                hall+=ext
    if unit:
        stats['unit witness']+=1
        return True
    groups=[]
    for d,moved,lim in pending:
        opts=[]
        def visit(v,loss,start):
            if v in H:
                opts.append(loss)
                return
            for j in range(start,4):
                if loss[j]<lim[j]:
                    l=list(loss)
                    l[j]+=1
                    visit(dec(v,j),tuple(l),j)
        visit(moved,(0,0,0,0),0)
        if not opts:
            stats['empty frontier']+=1
            return False
        keep=[]
        for o in sorted(opts,key=sum):
            if not any(all(u[j]<=o[j] for j in K) for u in keep):
                keep.append(o)
        groups.append((d,keep))
    # Exact separating inequalities; no floating verdict of infeasibility is used.
    residual=np.array(cap)@W
    for d,opts in groups:
        residual-=d*(np.array(opts)@W).min(axis=0)
    if residual.min()<0:
        stats['integer weight cut']+=1
        return False
    cols=sum(len(opts) for _,opts in groups)
    A=np.zeros((len(groups)+4,cols),dtype=np.int64)
    t=0
    for k,(d,opts) in enumerate(groups):
        for o in opts:
            A[k,t]=1
            A[len(groups):,t]=o
            t+=1
    ds=[d for d,_ in groups]
    lo=np.array(ds+[0]*4)
    hi=np.array(ds+list(cap))
    res=milp(c=np.zeros(cols),integrality=np.ones(cols),
             bounds=Bounds(0,np.inf),constraints=LinearConstraint(A,lo,hi))
    if res.x is not None:
        x=np.rint(res.x).astype(np.int64)
        if (x>=0).all() and (lo<=A@x).all() and (A@x<=hi).all():
            stats['checked multiple-loss witness']+=1
            return True
    ans=sat_allocation(groups,cap)
    stats['exact SAT fallback '+str(ans)]+=1
    return ans

total=Counter()
passed=Counter()
good=[]
bad=[]
for c in sorted(profiles(1,26,67),key=mass):
    N=mass(c)
    if sum(c)==26:
        if c[1]<=caps2[c[0]] and 55<=N and 2*N<=130+c[0]:
            total[N]+=1
            # H only includes profiles of at most 25 blocks: every initial
            # shift is forced to incur a loss, by minimality of support.
            if feasible(c):
                passed[N]+=1
                good.append(c)
            else:
                bad.append(c)
        continue
    if feasible(c):
        E.add(c)
        H.add(c)
    elif any(dec(c,j,j-1) in H for j in range(1,5) if c[j]):
        H.add(c)

print("E,H:",len(E),len(H),"allocation decisions:",dict(stats))
print("N, tested, retained:",[(N,total[N],passed[N]) for N in sorted(total)])
print("lowest-support survivors:",[c for c in good if mass(c)==min(map(mass,good))])
print("first discarded:",bad[:12])
```
