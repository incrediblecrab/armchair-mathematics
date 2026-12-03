```python
# A lost block can be recovered. Write y=x^i, with i in the shifted
# size-r block. If A is lost then y^(A union {i})=x^A. The enlarged A
# is disjoint from the shortened block and all other surviving blocks.
# With exactly one loss this gives 26 blocks on the SAME N coordinates.
# By minimality of N they must already be minimal. Thus a one-loss
# transition must lead to another retained initial profile at this N.
from collections import Counter
from functools import lru_cache
from itertools import product
from math import gcd
import numpy as np

caps = (22,20,18,16,13,10)
marked = (0,20,18,16,13,9)
first58 = {(0,20,6,0,0),(1,18,7,0,0),(2,16,8,0,0)}
J = range(4)  # size-five blocks have zero loss budget
W = np.array([w for w in product(range(7),repeat=4) if gcd(*w)==1],
             dtype=np.int64).T
INF = 100000

def initial(N):
    for a,d,e in product(range(6),range(23),range(27)):
        if d>caps[a] or 2*N>130+a:
            continue
        rest=26-a-d-e
        g=N-a-2*d-3*e-4*rest
        if 0<=g<=rest:
            yield (a,d,e,rest-g,g)

def data(c,r):
    # r is the zero-based size index of the shifted block.
    moved=list(c)
    moved[r]-=1
    moved[r-1]+=1
    limit=tuple(c[j]-int(j==r) for j in J)
    units={}
    multi=[]
    def visit(loss,start,n):
        if n:
            a=moved[0]-loss[0]
            d=moved[1]-loss[1]
            # Ignore all blocks larger than pairs. Nonminimal surviving
            # pairs can only shrink to singletons, which cannot repair a
            # violation since both cap tables decrease by at least 1.
            # If r=1, the shortened singleton is marked: i is outside
            # the unrecovered packing and sensitive at its endpoint.
            ok=(a<=5 and d<=(marked if r==1 else caps)[a])
            # Recover any one lost singleton as a pair; i now lies inside
            # this pair, so apply the UNmarked cap to the enlarged packing.
            if ok and loss[0]:
                ok=d+1<=caps[a]
            if ok:
                if n==1:
                    j=next(j for j in J if loss[j])
                    target=moved.copy()
                    target[j]-=1
                    target[j+1]+=1
                    units[j]=tuple(target)
                    # Don't prune here: this same-support successor may
                    # be discarded in a later round.
                else:
                    multi.append(loss)
                    return
        for j in range(start,4):
            if loss[j]<limit[j]:
                v=list(loss)
                v[j]+=1
                visit(tuple(v),j,n+1)
    visit((0,0,0,0),0,0)
    # Minimum weighted cost of a multiple loss; the one-loss options
    # will be added afresh for the current set of same-support profiles.
    floor=(np.min(np.array(multi,dtype=np.int64)@W,axis=0)
           if multi else np.full(W.shape[1],INF,dtype=np.int64))
    return (r+1)*c[r],units,floor

for N in range(58,68):
    pool=set(initial(N))
    if N==58:
        pool &= first58
    info={c:[data(c,r) for r in range(1,5) if c[r]] for c in pool}
    budget={c:np.array([(4-j)*c[j] for j in J])@W for c in pool}
    trace=[len(pool)]
    while pool:
        keep=set()
        for c in pool:
            left=budget[c].copy()
            for demand,units,floor in info[c]:
                cost=floor
                for j,target in units.items():
                    if target in pool:
                        cost=np.minimum(cost,W[j])
                left-=demand*cost
            # A negative component is an exact integer certificate:
            # even the cheapest allocation exceeds that weighted budget.
            if left.min()>=0:
                keep.add(c)
        if keep==pool:
            break
        pool=keep
        trace.append(len(pool))
    print("N, fixed-point trace:",N,trace,
          "first retained:",sorted(pool)[:3],flush=True)
```
