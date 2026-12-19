```python
from functools import lru_cache
from collections import Counter
import time
import numpy as np
from pysat.solvers import Solver

# Project the label search onto the closing matrix Z. There are at least
# h=k-sum(interior deficits) vertex-disjoint transversals of the interior
# cliques: deleting fewer than h vertices still leaves a transversal by
# successive reach expansion (reachable and next-unreachable form a red
# clique). Thus Menger applies. For an all-blue closing rectangle S x T,
# each transversal either starts red to all S or ends red to all T.
# The possible sizes of both classes are bounded by actual red alternating
# prefixes in Z, not merely by the cardinalities of S,T.
class CNF:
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

def ends(k,L,R):
    f=CNF()
    Z=[[f.var() for j in range(R)] for i in range(L)]
    # A(i,j,s): red prefix of s crossing edges ending at left i,
    # whose last right vertex is <=j (both ends numbered outside-in).
    @lru_cache(None)
    def A(i,j,s):
        if s==0:return 1
        if j<0 or i<0:return -1
        return f.gate(A(i,j-1,s),-Z[i][j],B(i-1,j,s-1))
    @lru_cache(None)
    def B(i,j,s):
        if s==0:return 1
        if j<0 or i<0:return -1
        return f.gate(B(i-1,j,s),-Z[i][j],A(i,j-1,s-1))
    P=[[A(i,R-1,s) for s in range(k+1)] for i in range(L)]
    Q=[[B(L-1,j,s) for s in range(k+1)] for j in range(R)]
    for W in (P,Q):
        for i,row in enumerate(W):
            s=k-len(W)+i+1
            if s<=k:f.add(-row[s])
    return f,Z,P,Q

@lru_cache(None)
def tables(k,L):
    # Minimal t for a forced red P_(k+1) if the first t middle
    # vertices (after restriction) are red to S. Row 0 has no prefix.
    # Row 1+x uses a prefix with p edges ending at x, then starts the
    # extension at x. Only the relative order of the t vertices matters.
    n=1<<L
    out=np.full((L+1,k+1,n),k+2,dtype=np.int16)
    members=[tuple(i for i in range(L) if m>>i&1) for m in range(n)]
    for m,I in enumerate(members):
        t=k+2
        for s,y in enumerate(I,1):
            t=min(t,max(s,k+1-s))
            if 2*s+L-1-y>k:t=min(t,s)
        out[0,:,m]=t
        for ix,x in enumerate(I):
            for p in range(k+1):
                t=k+2
                for s,y in enumerate(I[ix:],1):
                    t=min(t,max(s,k+1-p-s))
                    if p+2*s-1+L-1-y>k:t=min(t,s-1)
                out[1+x,p,m]=t
    return out,members

def evaluate(k,words,Zbits,model):
    L=len(words); tb,I=tables(k,L)
    pre=[max(s for s,v in enumerate(row) if v in model) for row in words]
    val=tb[np.arange(L+1),[0]+pre,:]
    return np.min(val,axis=0),pre,tb,I

def shrunk_clause(k,h,m,n,D,F,Z,P,Q):
    ca,pa,a,I=D;cb,pb,b,J=F
    for i in I[m]:
        u=m^(1<<i)
        if int(ca[u])+int(cb[n])<=h+1:m=u
    for j in J[n]:
        v=n^(1<<j)
        if int(ca[m])+int(cb[v])<=h+1:n=v
    def reasons(tb,pre,mask,W,bound):
        best=(100,None,None)
        for i in (0,)+tuple(x+1 for x in range(len(pre)) if mask>>x&1):
            for s in range(1+(pre[i-1] if i else 0)):
                t=int(tb[i,s,mask])
                if t<=bound and s<best[0]:
                    best=(s,t,-W[i-1][s] if i and s else None)
                    break
        assert best[1] is not None
        return best[1:]
    ta,ra=reasons(a,pa,m,P,h+1-int(cb[n]))
    _,rb=reasons(b,pb,n,Q,h+1-ta)
    c=[-Z[i][j] for i in I[m] for j in J[n]]
    if ra is not None:c.append(ra)
    if rb is not None:c.append(rb)
    return tuple(sorted(set(c)))

def check(k,l,r,secs):
    L,R=k-l,k-r
    h=k-(6-l-r)
    f,Z,P,Q=ends(k,L,R)
    # Seed with all short unconditional rectangle obstructions.
    ta,I=tables(k,L);tb,J=tables(k,R)
    aa=ta[0,0];bb=tb[0,0]
    for m in range(1,1<<L):
        if len(I[m])>4:continue
        for n in np.flatnonzero(bb<=h+1-int(aa[m])):
            if not n or len(I[m])*len(J[n])>12:continue
            if any(aa[m^(1<<i)]+bb[n]<=h+1 for i in I[m]):continue
            if any(aa[m]+bb[n^(1<<j)]<=h+1 for j in J[n]):continue
            f.add(*(-Z[i][j] for i in I[m] for j in J[n]))
    start=time.monotonic(); iterations=0;learned=0
    with Solver(name='cadical195',bootstrap_with=f.cl) as solver:
        while time.monotonic()-start<secs:
            solver.conf_budget(18000)
            res=solver.solve_limited()
            if res is None:continue
            if not res:return "excluded",iterations,learned
            model={v for v in solver.get_model() if v>0}
            rows=[sum(1<<j for j,z in enumerate(row) if z in model) for row in Z]
            D=evaluate(k,P,rows,model);F=evaluate(k,Q,None,model)
            ca,cb=D[0],F[0]
            common=[(1<<R)-1]*(1<<L)
            clauses=set()
            for m in range(1,1<<L):
                low=m&-m
                n=common[m]=common[m-low]&rows[low.bit_length()-1]
                if n and int(ca[m])+int(cb[n])<=h+1:
                    clauses.add(shrunk_clause(k,h,m,n,D,F,Z,P,Q))
            if not clauses:
                return "relaxation SAT",iterations,learned
            for c in clauses:solver.add_clause(c)
            iterations+=1;learned+=len(clauses)
    return "timeout",iterations,learned

start=time.monotonic()
for k in (11,12):
    counts=Counter()
    for l,r in [(1,1),(1,2),(2,2),(1,3),(2,3),(3,3),(1,4),(2,4),(1,5)]:
        res,it,clauses=check(k,l,r,10)
        counts[res]+=1
        print("k, end deficits, projected result, models cut, clauses:",
              k,(l,r),res,it,clauses,flush=True)
    print("summary",k,dict(counts),"elapsed",round(time.monotonic()-start,1),flush=True)
```
