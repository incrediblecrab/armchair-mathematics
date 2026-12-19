```python
from functools import lru_cache
from itertools import combinations
from collections import Counter
import time, threading
import numpy as np
from pysat.solvers import Solver

# Self-contained: no files from earlier runs are needed.
@lru_cache(None)
def table(k,w):
    gain = []
    pred = []
    members = []
    for m in range(1<<w):
        I = tuple(i for i in range(w) if (m>>i)&1)
        g = len(I)
        for s,i in enumerate(I,1):
            if 2*s+w-i-1 > k:
                g=max(g,k-s+1)
                break
        gain.append(g)
        pred.append(max((gain[m^(1<<i)] for i in I),default=-1))
        members.append(I)
    return np.array(gain),np.array(pred),members

def check(k,l,r):
    L,R=k-l,k-r
    g,h,I=table(k,L)
    G,H,J=table(k,R)
    bound=k+6-l-r
    # End indices in e are numbered from their respective outside ends.
    e=[[1+i*R+j for j in range(R)] for i in range(L)]
    top=L*R+1
    T=top
    clauses=[[T]]
    def add(*c):
        if T not in c:
            clauses.append([x for x in c if x!=-T])
    def gate(x,y,z):
        nonlocal top
        if x==T: return T
        if y==-T or z==-T: return x
        if y==T and z==T: return T
        if x==-T and y==T: return z
        if x==-T and z==T: return y
        top+=1
        t=top
        add(-x,t); add(-y,-z,t); add(-t,x,y); add(-t,x,z)
        return t

    @lru_cache(None)
    def path(i,j,s,rev):
        if j-i+1<s: return -T
        if s==1 or j<L or i>=L: return T
        red=-e[i][L+R-1-j]
        if rev:
            return gate(path(i+1,j,s,1),red,path(i,j-1,s-1,0))
        return gate(path(i,j-1,s,0),red,path(i+1,j,s-1,1))
    for v in range(L+R):
        add(-path(v,L+R-1,k+1,0)); add(-path(0,v,k+1,1))

    # Red cross edges of an alternating path form an outside-in staircase
    # followed by a free tail in a single clique. Add short such clauses
    # explicitly as well as encoding *all* paths by the recurrence.
    short=set()
    for U,V,swap in ((L,R,False),(R,L,True)):
        for t in (1,2,3,4,5):
            n1=(t+2)//2
            n2=(t+1)//2
            if n1>U or n2>V: continue
            for A in combinations(range(U),n1):
                for B in combinations(range(V),n2):
                    # After t cross edges the current vertex is on side
                    # B for t odd, A for t even. Continue entirely there.
                    tail=V-1-B[-1] if t%2 else U-1-A[-1]
                    if t+1+tail<k+1: continue
                    cells=[(A[(z+1)//2],B[z//2]) for z in range(t)]
                    short.add(tuple(sorted(e[y][x] if swap else e[x][y]
                                           for x,y in cells)))
    clauses.extend(short)

    # If an entire S x T is blue, no blue transversal can join S to T.
    # From S, at least gain(S)-d1 vertices are reachable in layer 1:
    # S times the unreachable set is red, so that set has <=k-gain(S)
    # vertices (red clique bound and red staircase-plus-tail bound).
    # At later layers reach loses at most that layer's deficit, by the
    # red clique bound. Applying this from both ends and intersecting in
    # one interior layer yields gain(S)+gain(T) <= k+sum(interior deficits).
    # Enumerate just inclusion-minimal violations; gain is monotone.
    nb=0
    with Solver(name='g4',bootstrap_with=clauses) as sol:
        for m in range(1,1<<L):
            for n in np.flatnonzero((g[m]+G>bound)&(h[m]+G<=bound)&(g[m]+H<=bound)):
                sol.add_clause([-e[i][j] for i in I[m] for j in J[n]])
                nb+=1
        alarm=threading.Timer(7,sol.interrupt)
        alarm.start()
        try:
            ans=sol.solve_limited(expect_interrupt=True)
        finally:
            alarm.cancel()
            alarm.join()
        return ans,len(short),nb,sol.accum_stats()['conflicts']

def profiles(b):
    def gen(n,t):
        if n==1: yield (t,); return
        for x in range(t+1):
            for z in gen(n-1,t-x): yield (x,)+z
    for z in gen(b,4):
        d=(z[0]+1,)+z[1:-1]+(z[-1]+1,)
        if d<=d[::-1]: yield d

start=time.monotonic()
for k in (11,12):
    result={}
    for l,r in sorted({tuple(sorted((d[0],d[-1]))) for d in profiles(5)}):
        ans,nr,nb,c=check(k,l,r)
        result[l,r]=ans
        print("k, end deficits, end relaxation, short red clauses, blue rectangle clauses, conflicts:",
              k,(l,r),ans,nr,nb,c,flush=True)
    for b in (5,6,7):
        print("k,b",k,b,"profile multiplicities (False=excluded; True=relaxation only):",
              dict(Counter(str(result[tuple(sorted((d[0],d[-1])))]) for d in profiles(b))),
              flush=True)
print("elapsed",round(time.monotonic()-start,1))
```
