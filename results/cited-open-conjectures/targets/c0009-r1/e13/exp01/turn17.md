```python
from functools import lru_cache
from collections import Counter
import time
from pysat.solvers import Solver

# Repeat the ordered-track projection with an independent encoding.
# Factor each triple at its LAST closing edge. Its prefix uses only
# the ends; its suffix starts at the same endpoint and uses only that
# end and its neighboring track ends. This keeps both original orders.
class CNF:
    def __init__(self):
        self.n=1
        self.cl=[[1]]
    def var(self):
        self.n+=1
        return self.n
    def add(self,*c):
        if 1 not in c:self.cl.append([z for z in c if z!=-1])
    def gate(self,x,y,z):
        if x==1 or y==z==1:return 1
        if y==-1 or z==-1 or x in (y,z) or y==-z:return x
        if x==-1 and y==1:return z
        if x==-1 and (z==1 or y==z):return y
        t=self.var()
        self.add(-x,t);self.add(-y,-z,t);self.add(-t,x,y);self.add(-t,x,z)
        return t
    def mat(self,a,b):
        return [[self.var() for _ in range(b)] for _ in range(a)]
    @lru_cache(None)
    def card(self,W,s):
        if s<=0:return 1
        if len(W)<s:return -1
        return self.gate(self.card(W[:-1],s),W[-1],self.card(W[:-1],s-1))
    @lru_cache(None)
    def gain(self,k,W,s):
        # A red rectangle W x T requires gain(W)+|T|<=k.
        z=self.card(W,s)
        for t in range(1,min(k+1-s,len(W))+1):
            n=min(len(W),len(W)-k+2*t-1)
            if n>=t:z=self.gate(z,1,self.card(W[:n],t))
        return z

def build(k,l,r):
    L,R=k-l,k-r
    h=k-6+l+r
    f=CNF()
    Z=f.mat(L,R)
    @lru_cache(None)
    def pref(i,j,s,right):
        if s==0:return 1
        if min(i,j)<0:return -1
        if right:return f.gate(pref(i-1,j,s,1),-Z[i][j],pref(i,j-1,s-1,0))
        return f.gate(pref(i,j-1,s,0),-Z[i][j],pref(i-1,j,s-1,1))
    P=[[pref(i,R-1,s,0) for s in range(k+1)] for i in range(L)]
    Q=[[pref(L-1,j,s,1) for s in range(k+1)] for j in range(R)]
    mats=[(f.mat(L,h),f.mat(R,h)) for _ in range(2)]
    for B,V in ((mats[0][0],P),(mats[1][1],Q)):
        n=len(B);m=n+h
        @lru_cache(None)
        def tail(i,j,s,rev):
            if j-i+1<s:return -1
            if s<=1 or j<n or i>=n:return 1
            red=-B[i][j-n]
            if rev:return f.gate(tail(i+1,j,s,1),red,tail(i,j-1,s-1,0))
            return f.gate(tail(i,j-1,s,0),red,tail(i+1,j,s-1,1))
        for i in range(m):
            f.add(-tail(i,m-1,k+1,0));f.add(-tail(0,i,k+1,1))
        for i in range(n):
            for p in range(1,k+1):
                f.add(-V[i][p],-tail(i,m-1,k+1-p,0))
            # If x sees the uth track end by red, the path can use
            # every earlier track end as a tail.
            for u in range(h):f.add(-V[i][k-1-u],B[i][u])
        tail.cache_clear()
    for A,B in mats:
        for i in range(L):
            for j in range(R):
                shared=[f.gate(-1,x,y) for x,y in zip(A[i],B[j])]
                f.add(Z[i][j],*shared)
                for z in shared:f.add(-Z[i][j],-z)
        for X,Y,T in ((A,B,Z),(B,A,list(zip(*Z)))):
            for u in range(h):
                W=tuple(row[u] for row in X)
                V=tuple(row[u] for row in Y)
                for s in range(1,len(V)+1):
                    f.add(-f.card(V,s),-f.gain(k,W,k+1-s))
                for i,row in enumerate(T):
                    f.add(X[i][u],*(f.gate(-1,z,col[u]) for z,col in zip(row,Y)))
    for side in range(2):
        for U,V in zip(mats[0][side],mats[1][side]):
            for s in range(1,h+1):
                a=f.card(tuple(U),s);b=f.card(tuple(V),s)
                f.add(-a,b);f.add(a,-b)
    # A blue closing edge forces disjoint terminal row sets in the
    # matching, regardless of the two orders.
    for i,W in enumerate(mats[0][0]):
        for j,V in enumerate(mats[1][1]):
            for s in range(1,h+1):
                f.add(-Z[i][j],-f.card(tuple(W),s),-f.card(tuple(V),h+1-s))
    return f,mats

def check(k,l,r,seconds):
    f,mats=build(k,l,r)
    start=time.monotonic();sent=0;models=0;seen=set()
    with Solver(name='cadical195') as sol:
        while time.monotonic()-start<seconds:
            for c in f.cl[sent:]:sol.add_clause(c)
            sent=len(f.cl)
            sol.conf_budget(14000)
            res=sol.solve_limited()
            if res is None:continue
            if not res:return 'excluded',models,len(seen),sol.accum_stats()['conflicts']
            pos={v for v in sol.get_model() if v>0}
            changed=False
            for side in range(2):
                U,V=mats[0][side],mats[1][side]
                def cols(M):
                    return Counter(sum(1<<j for j,row in enumerate(M) if row[t] in pos)
                                   for t in range(len(M[0])))
                c,d=cols(U),cols(V)
                if c==d:continue
                def diff(m):
                    return sum(v for a,v in c.items() if a&m==m)!=sum(
                           v for a,v in d.items() if a&m==m)
                for m in sorted(set(c)|set(d)):
                    if not diff(m):continue
                    for j in range(len(U)):
                        if m>>j&1 and diff(m^(1<<j)):m^=1<<j
                    if (side,m) in seen:continue
                    seen.add((side,m));changed=True
                    def indicators(M):
                        return tuple(f.card(tuple(col[j] for j in range(len(M)) if m>>j&1),
                                            m.bit_count()) for col in zip(*M))
                    S,T=indicators(U),indicators(V)
                    for s in range(1,len(S)+1):
                        a=f.card(S,s);b=f.card(T,s)
                        f.add(-a,b);f.add(a,-b)
            if not changed:return 'matching projection SAT only',models,len(seen),sol.accum_stats()['conflicts']
            models+=1
        return 'unknown',models,len(seen),sol.accum_stats()['conflicts']

start=time.monotonic()
for k in (11,12):
    ctr=Counter()
    for l,r in [(1,2),(1,3),(2,2),(2,3),(1,4),(2,4),(3,3)]:
        result=check(k,l,r,16)
        ctr[result[0]]+=1
        print("k, end deficits, ordered projection/status/models/cuts/conflicts",
              k,(l,r),result,flush=True)
        CNF.card.cache_clear();CNF.gain.cache_clear()
    print("summary",k,dict(ctr),"elapsed",round(time.monotonic()-start,1),flush=True)
```
