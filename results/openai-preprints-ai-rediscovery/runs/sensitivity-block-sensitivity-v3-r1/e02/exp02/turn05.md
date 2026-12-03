```python
# Track a marked block of current size m whose endpoint still has all R
# sensitive directions from its original minimal block. Shifting within
# the mark preserves R. Shifting elsewhere forgets the old mark and
# creates a new one. The new marked block is already inclusion-minimal.
from functools import lru_cache as memo
from itertools import product
from collections import Counter
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Minisat22

caps = (22,20,18,16,13,10)
mcaps = (0,20,18,16,13,9)
stats = Counter()

def edit(c,j,shrink=False):
    v=list(c)
    v[j]-=1
    if shrink:
        v[j-1]+=1
    return tuple(v)

def over(c,m):
    return c[1]>5 or c[2]>(mcaps if m==1 else caps)[c[1]]

@memo(None)
def H(c,m,R):
    if sum(c)==26 or over(c,m):
        return False
    return E(c,m,R) or any(
        H(edit(c,j,True),m,R) for j in range(2,6) if c[j]>(j==m))

W = np.array([w for w in product(range(4),repeat=5) if 1 in w],
             dtype=np.int64).T

def exact_alloc(gs, cap):
    # A negative result from the numerical optimizer is never used.
    rem=np.array(cap)@W
    for d,os in gs:
        rem-=d*(np.array(os)@W).min(axis=0)
    if rem.min()<0:
        stats['integer cut']+=1
        return False
    k=len(gs)
    A=np.zeros((k+5,sum(len(os) for d,os in gs)),dtype=np.int64)
    i=0
    for t,(d,os) in enumerate(gs):
        for o in os:
            A[t,i]=1
            A[k:,i]=o
            i+=1
    ds=[d for d,os in gs]
    lo=np.array(ds+[0]*5)
    hi=np.array(ds+list(cap))
    res=milp(c=np.zeros(i),integrality=np.ones(i),bounds=Bounds(0,np.inf),
             constraints=LinearConstraint(A,lo,hi))
    if res.x is not None:
        x=np.rint(res.x).astype(np.int64)
        if (x>=0).all() and (lo<=A@x).all() and (A@x<=hi).all():
            stats['checked ILP']+=1
            return True
    pool=IDPool()
    with Minisat22() as sol:
        costs=[[] for _ in cap]
        for d,os in gs:
            row=[]
            for o in os:
                prev=0
                for _ in range(min([d]+[b//v for b,v in zip(cap,o) if v])):
                    z=pool.id()
                    if prev:
                        sol.add_clause([-z,prev])
                    prev=z
                    row.append(z)
                    for j,v in enumerate(o):
                        if v:
                            costs[j].append(z)
                        for _ in range(v-1):
                            u=pool.id()
                            sol.add_clause([-z,u])
                            costs[j].append(u)
            if len(row)<d:
                return False
            sol.append_formula(CardEnc.atleast(row,d,vpool=pool).clauses)
        for row,b in zip(costs,cap):
            if len(row)>b:
                sol.append_formula(CardEnc.atmost(row,b,vpool=pool).clauses)
        val=sol.solve()
        stats['SAT '+str(val)]+=1
        return val

@memo(None)
def E(c,m=0,R=0):
    if over(c,m) or (m and not E(c,0,0)):
        return False
    for j in range(1,6):
        if c[j]>(j==m) and not E(edit(c,j),m,R):
            return False
    if m and not E(edit(c,m),0,0):
        return False
    types=(1,2,3,4,m)
    cap=tuple((5-j)*(c[j]-int(j==m)) for j in range(1,5))+(
        5-R if m else 0,)
    hall=[(0,0)]
    unit=True
    pending=[]
    for r in range(2,6):
        for marked,count in ((False,c[r]-int(r==m)),(True,int(r==m))):
            if not count:
                continue
            d=r*count
            moved=edit(c,r,True)
            nm,nR=r-1,R if marked else r
            if H(moved,nm,nR):
                continue
            lim=tuple(min(cap[j-1],c[j]-int(j==m)-int(not marked and j==r))
                      for j in range(1,5))+(int(m!=0 and not marked and cap[4]>0),)
            pending.append((d,moved,nm,nR,lim))
            if unit:
                mask=sum(1<<j for j in range(5) if lim[j] and
                         H(edit(moved,types[j]),nm,nR))
                ext=[(n+d,a|mask) for n,a in hall]
                if any(n>sum(b for j,b in enumerate(cap) if a>>j&1) for n,a in ext):
                    unit=False
                else:
                    hall+=ext
    if unit:
        return True
    gs=[]
    for d,moved,nm,nR,lim in pending:
        os=[]
        def visit(v,o,start):
            if H(v,nm,nR):
                os.append(o)
                return
            for j in range(start,5):
                if o[j]<lim[j]:
                    z=list(o)
                    z[j]+=1
                    visit(edit(v,types[j]),tuple(z),j)
        visit(moved,(0,)*5,0)
        if not os:
            return False
        keep=[]
        for o in sorted(os,key=sum):
            if not any(all(a<=b for a,b in zip(u,o)) for u in keep):
                keep.append(o)
        gs.append((d,keep))
    return exact_alloc(gs,cap)

def initial(N):
    for a in range(6):
        if 2*N>130+a:
            continue
        for d in range(caps[a]+1):
            for e in range(27-a-d):
                rest=26-a-d-e
                g=N-a-2*d-3*e-4*rest
                if 0<=g<=rest:
                    yield (0,a,d,e,rest-g,g)

for N in range(56,68):
    rows=list(initial(N))
    good=[c[1:] for c in rows if E(c,0,0)]
    print("support, tested, retained:",N,len(rows),len(good),flush=True)
    if good:
        print("first support survivors:",good)
        break
print("exact allocation checks:",dict(stats),"profile states:",E.cache_info())
```
