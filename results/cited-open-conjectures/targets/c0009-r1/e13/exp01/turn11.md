```python
from functools import lru_cache
from collections import Counter
import time
from pysat.solvers import Solver

# Project the label model onto h disjoint interior transversals. Their
# two terminal blue neighborhoods X_t,Y_t must form a RED rectangle
# in the closing matrix. The same h rectangles must simultaneously
# meet every demand from both ends (the individual-rectangle test did
# not enforce this). Enlarging each rectangle to a maximal one only
# makes our necessary terminal constraints easier.
class Formula:
    def __init__(self):
        self.n=1
        self.cl=[[1]]
    def var(self):
        self.n+=1
        return self.n
    def add(self,*l):
        if 1 not in l:self.cl.append([v for v in l if v!=-1])
    def gate(self,x,y,z):
        if x==1 or y==z==1:return 1
        if y==-1 or z==-1 or x in (y,z) or y==-z:return x
        if x==-1 and y==1:return z
        if x==-1 and (z==1 or y==z):return y
        t=self.var()
        self.add(-x,t);self.add(-y,-z,t);self.add(-t,x,y);self.add(-t,x,z)
        return t

def build(k,l,r):
    L,R=k-l,k-r
    h=k-6+l+r
    f=Formula()
    Z=[[f.var() for y in range(R)] for x in range(L)]
    @lru_cache(None)
    def pref(i,j,s,right):
        if s==0:return 1
        if min(i,j)<0:return -1
        if right:return f.gate(pref(i-1,j,s,1),-Z[i][j],pref(i,j-1,s-1,0))
        return f.gate(pref(i,j-1,s,0),-Z[i][j],pref(i-1,j,s-1,1))
    P=[[pref(i,R-1,s,0) for s in range(k+1)] for i in range(L)]
    Q=[[pref(L-1,j,s,1) for s in range(k+1)] for j in range(R)]
    for V in (P,Q):
        for i,row in enumerate(V):f.add(-row[k-len(V)+1+i])
    X=[[f.var() for _ in range(h)] for i in range(L)]
    Y=[[f.var() for _ in range(h)] for i in range(R)]
    for t in range(h):
        for i in range(L):
            for j in range(R):
                f.add(-Z[i][j],-X[i][t],-Y[j][t])
        for B,C,M in ((X,Y,Z),(Y,X,list(zip(*Z)))):
            for i,line in enumerate(M):
                witnesses=[f.gate(-1,z,col[t]) for z,col in zip(line,C)]
                f.add(B[i][t],*witnesses)
    # Tracks are interchangeable in this projection.
    for t in range(h-1):
        eq=1
        for row in X:
            a,b=row[t:t+2]
            f.add(-eq,-a,b)
            nxt=f.var()
            f.add(-eq,a,b,nxt);f.add(-eq,-a,-b,nxt)
            eq=nxt
    return f,(X,Y),(P,Q),h

@lru_cache(None)
def member(n):
    return [tuple(i for i in range(n) if m>>i&1) for m in range(1<<n)]

# Number of tracks red to every point of I needed to force a path.
# reason=(x,p) means a p-crossing-edge red prefix ending at x.
@lru_cache(None)
def threshold(k,n,I,x,p):
    if not I:return k+2
    if x<0:
        t=k+1-len(I)
        for s,y in enumerate(I,1):
            if 2*s+n-1-y>k:t=min(t,s)
        return t
    U=I[I.index(x):]
    t=max(0,k+1-p-len(U))
    for s,y in enumerate(U,1):
        if p+2*s-1+n-1-y>k:t=min(t,s-1)
    return t

def check(k,l,r,sec):
    f,XY,PQ,h=build(k,l,r)
    cache={}; sent=0; cuts=0
    # Allocate cardinality thresholds lazily, sharing all clauses across
    # prefixes and all choices of the obstructing track subset.
    def bound(side,I,x,p):
        nonlocal cuts
        B=XY[side];P=PQ[side];n=len(B)
        t=threshold(k,n,I,x,p)
        if t>h:return
        key=(side,I)
        if key not in cache:
            row=[1]+[-1]*h
            for j in range(h):
                a=f.var()
                for i in I:f.add(-a,-B[i][j])
                f.add(a,*(B[i][j] for i in I))
                old=row
                row=[1]+[f.gate(old[s],a,old[s-1]) for s in range(1,h+1)]
            cache[key]=row
        f.add(-cache[key][t],-(P[x][p] if x>=0 else 1))
        cuts+=1
    for side,B in enumerate(XY):
        n=len(B)
        for i in range(n):
            for p in range(k-n+i+1):
                bound(side,(i,),i,p)
        for I in member(n)[1:]:
            if len(I)==2 or I==tuple(range(n)):bound(side,I,-1,0)
    start=time.monotonic();models=0
    with Solver(name='cadical195') as sol:
        while time.monotonic()-start<sec:
            for c in f.cl[sent:]:sol.add_clause(c)
            sent=len(f.cl)
            sol.conf_budget(18000)
            res=sol.solve_limited()
            if res is False:return 'excluded',models,cuts
            if res is None:continue
            model={v for v in sol.get_model() if v>0}
            violations=set()
            for side,(B,P) in enumerate(zip(XY,PQ)):
                n=len(B); members=member(n)
                pre=[max(s for s,v in enumerate(row) if v in model) for row in P]
                missing=[sum(1<<j for j,z in enumerate(row) if z not in model) for row in B]
                common=[(1<<h)-1]*(1<<n)
                for m,I in enumerate(members[1:],1):
                    low=m&-m
                    W=common[m]=common[m-low]&missing[low.bit_length()-1]
                    t=W.bit_count()
                    if not t:continue
                    reason=None
                    if threshold(k,n,I,-1,0)<=t:reason=(-1,0)
                    else:
                        for x in I:
                            if threshold(k,n,I,x,pre[x])<=t:
                                p=next(p for p in range(pre[x]+1) if threshold(k,n,I,x,p)<=t)
                                reason=(x,p)
                                break
                    if reason is None:continue
                    x,p=reason
                    S=I
                    for y in I:
                        if y==x:continue
                        J=tuple(z for z in S if z!=y)
                        if threshold(k,n,J,x,p)<=t:S=J
                    violations.add((side,S,x,p))
            if not violations:return 'projected SAT',models,cuts
            for violation in sorted(violations):bound(*violation)
            models+=1
    return 'unknown',models,cuts

start=time.monotonic()
for k in (11,12):
    ctr=Counter()
    for l,r in [(1,1),(1,2),(2,2),(1,3),(2,3),(3,3),(1,4),(2,4),(1,5)]:
        res,m,c=check(k,l,r,12)
        ctr[res]+=1
        print("k, end deficits, joint track result, models cut, bounds:",k,(l,r),res,m,c,flush=True)
    print("summary",k,dict(ctr),"elapsed",round(time.monotonic()-start,1),flush=True)
```
