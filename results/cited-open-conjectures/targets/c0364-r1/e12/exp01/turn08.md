```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from time import monotonic
import numpy as np
from pysat.solvers import Solver

# Hard corner: both leading gaps zero and mu2=mu3. Fix a deficit
# profile, NOT widths. At fixed deficits every off-diagonal LR array
# persists under componentwise increases of the two input gap vectors.
start = monotonic()

@lru_cache(None)
def small(A,B,C):
    if any(x>y for x,y in zip(A,C)) or sum(A)+sum(B)!=sum(C):
        return 0
    cells=[(i,j) for i in range(len(C)) for j in range(C[i]-1,A[i]-1,-1)]
    grid,used={},[0]*len(B)
    def rec(k):
        if k==len(cells): return 1
        i,j=cells[k]
        ans=0
        for t in range(grid.get((i-1,j),-1)+1,min(i,grid.get((i,j+1),len(B)-1))+1):
            if used[t]>=B[t] or (t and used[t]>=used[t-1]): continue
            grid[i,j]=t
            used[t]+=1
            ans+=rec(k+1)
            used[t]-=1
            del grid[i,j]
            if ans>=2: return 2
        return ans
    return rec(0)

horn=[]
for r in range(1,8):
    S=list(combinations(range(8),r))
    P={I:tuple(x-i for i,x in reversed(list(enumerate(I)))) for I in S}
    bucket=defaultdict(list)
    for K in S: bucket[sum(P[K])].append(K)
    for I,J in product(S,repeat=2):
        for K in bucket[sum(P[I])+sum(P[J])]:
            if small(P[I],P[J],P[K])!=1: continue
            co=tuple(sum(t<=i for t in Z)-sum(t<=i for t in K)
                     for Z in (I,J) for i in range(7))
            assert min(co)>=0
            horn.append((co,K,1 if r in (1,7) else 2))
assert len(horn)==8499

def parts(g): return tuple(sum(g[i:]) for i in range(8))
def cost(p): return sum(t*(t-1)//2 for t in Counter(p).values())
def tableaus(l,u,n,cap):
    out=[]
    rows=[]
    def visit(i,used):
        if i==8:
            if used==u: out.append(tuple(rows))
            return
        prev=rows[-1] if rows else (0,)*8
        target=n[i]-l[i]
        row=[0]*8
        def put(j,left,above):
            if j>i:
                if left: return
                rows.append(tuple(row))
                visit(i+1,tuple(a+b for a,b in zip(used,row)))
                rows.pop()
                return
            hi=min(left,u[j]-used[j])
            if j: hi=min(hi,used[j-1]-used[j])
            if i: hi=min(hi,l[i-1]+above-l[i]-(target-left))
            lo=max(0,left-sum(u[t]-used[t] for t in range(j+1,i+1)))
            for v in range(lo,hi+1):
                row[j]=v
                put(j+1,left-v,above+prev[j])
                if cap is not None and len(out)>=cap: break
            row[j]=0
        put(0,target,0)
    visit(0,(0,)*8)
    return out

def requirements(R):
    X=[0]*7; Y=[0]*7
    for i in range(1,8):
        for j in range(i):
            X[i-1]=max(X[i-1],sum(R[i][:j+1])-sum(R[i-1][:j]))
        for j in range(1,i+1):
            Y[j-1]=max(Y[j-1],sum(R[k][j-1] for k in range(i,8))
                       -sum(R[k][j] for k in range(i+1,8)))
    return tuple(X+Y)

def experiment(D,budget):
    deadline=monotonic()+budget
    d=(0,)+D+(0,)
    eps=tuple(d[i+1]-d[i] for i in range(8))
    cur=tuple(eps[i]-eps[i+1] for i in range(7))
    assert cur[0]==D[1]-2 and D[0]==D[1]-1
    # nu gaps = lambda gaps + mu gaps - cur. Each screen is monotone.
    constraints={}
    def ge(a,b):
        if b>0: constraints[a]=max(b,constraints.get(a,0))
    def form(js): return tuple(int(i in js) for i in range(14))
    for a,K,b in horn: ge(a,b-sum(eps[k] for k in K))
    for i in range(7): ge(form((i,i+7)),cur[i])
    ge(form(range(7)),5); ge(form(range(7,14)),5)
    ge((1,)*14,5+sum(cur))
    # A true gap larger than U can be clipped to U without invalidating
    # a linear screen or closing any positive outer gap. A four-tableau
    # certificate at that clipped point then works at the original point.
    U=max(5,1+max(cur),max(constraints.values()),cur[0])
    aa=np.array(list(constraints),dtype=np.int32)
    bb=np.array(list(constraints.values()),dtype=np.int32)
    steps=Counter()
    witness=None
    def lit(i,v): return 1+i*U+v-1
    with Solver(name="g4") as sat:
        for i in range(14):
            for v in range(2,U+1): sat.add_clause([-lit(i,v),lit(i,v-1)])
        for i,v in ((0,0),(7,cur[0]),(8,0)):
            if v: sat.add_clause([lit(i,v)])
            if v<U: sat.add_clause([-lit(i,v+1)])
        while monotonic()<deadline and sat.solve():
            model=set(x for x in sat.get_model() if x>0)
            x=tuple(sum(lit(i,v) in model for v in range(1,U+1)) for i in range(14))
            l,u=parts(x[:7]),parts(x[7:])
            n=tuple(a+b-e for a,b,e in zip(l,u,eps))
            assert l[0]==l[1] and u[1]==u[2] and n[0]==n[1] and l[0]+u[1]-n[1]==1
            deficit=bb-aa@np.array(x,dtype=np.int32)
            if np.max(deficit)>0:
                # A violated weighted threshold. Every feasible vector
                # must exceed this model on at least one participating gap.
                idx=int(np.argmax(deficit))
                sat.add_clause([lit(i,x[i]+1) for i in range(14) if aa[idx,i] and x[i]<U])
                steps["linear"]+=1
                continue
            c=tuple(map(cost,(l,u,n)))
            if max(c)>9 or sum(c)>13:
                # To change any cost responsible for the failure, at least
                # one of its presently zero adjacent gaps must open.
                active=[k for k in range(3) if c[k]>9] or list(range(3))
                vs=set()
                for k in active:
                    p=(l,u,n)[k]
                    for i in range(7):
                        if p[i]==p[i+1]:
                            vs.update((i,) if k==0 else (7+i,) if k==1 else (i,i+7))
                sat.add_clause([lit(i,x[i]+1) for i in vs if x[i]<U])
                steps["cost"]+=1
                continue
            R=tableaus(l,u,n,4)
            if len(R)<4:
                print("SMALL EXACT FIBER",D,l,u,n,len(R),R,flush=True)
                return "small",steps
            thresholds=tuple(map(max,zip(*(requirements(t) for t in R))))
            assert all(a<=b for a,b in zip(thresholds,x))
            # The arrays remain distinct by their off-diagonal parts.
            assert len({tuple(t[i][:i] for i in range(8)) for t in R})==4
            sat.add_clause([-lit(i,v) for i,v in enumerate(thresholds) if v])
            steps["four"]+=1
            if witness is None:
                full=tableaus(l,u,n,None)
                cl=Counter(next((i-1 for i in range(2,8) if t[i][1]),0) for t in full)
                witness=(l,u,n,tuple(cl[i] for i in range(7)))
        status="exhausted" if not sat.solve() else "partial"
    print("PROFILE",D,status,"clip",U,"unique positive linear constraints",len(bb),
          "cuts",dict(steps),"first complete seven-count example",witness,flush=True)
    return status,steps

for D in ((2,3,3,4,3,3,2),(3,4,4,4,4,4,3),(2,3,4,4,4,3,2)):
    if monotonic()-start>220: break
    experiment(D,min(75,260-(monotonic()-start)))
```
