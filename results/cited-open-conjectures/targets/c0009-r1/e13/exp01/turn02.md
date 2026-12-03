```python
from pathlib import Path
import tempfile, sys
dirs = list(Path(".").glob("reflect47_fbeob2k0"))
work = dirs[0] if dirs else Path("/home/runner/work/_temp/w/reflect47_fbeob2k0")
sys.path.insert(0,str(work.resolve()))
src2 = r'''
from search import Formula, deficits
from functools import lru_cache
from collections import Counter
import numpy as np
from pysat.solvers import Solver

@lru_cache(None)
def stats(k,w):
    # A rectangle of red edges from S to T in the next clique requires
    # gain(S)+|T|<=k. At the s-th selected vertex at position p (1-based),
    # alternating 2s times and using the entire remaining tail gives 2s+w-p.
    wt=[]; gain=[]; down=[]; members=[]
    for mask in range(1<<w):
        M=[i for i in range(w) if mask>>i & 1]
        members.append(M); wt.append(len(M))
        g=len(M)
        for s,i in enumerate(M,1):
            if 2*s+w-(i+1)>k:
                g=max(g,k-s+1)
                break
        gain.append(g)
        down.append(max((gain[mask^(1<<i)] for i in M),default=-1))
    return np.array(wt),np.array(gain),np.array(down),members

def end_instance(k,l,r):
    # l,r are deficits. Both sets of vertices are numbered from the outside.
    L,R=k-l,k-r
    A,G,H,X=stats(k,L)
    B,J,K,Y=stats(k,R)
    f=Formula(); e=[[f.var() for y in range(R)] for x in range(L)]
    D=6-l-r
    # If S,T form a BLUE closing rectangle, no blue transversal connects
    # them. S reaches >=gain(S)-d1 vertices in clique 1; each subsequent
    # layer costs at most its deficit. Apply the same bound from T and
    # intersect in an interior clique: gain(S)+gain(T) <= k+D.
    # Only inclusion-minimal violating rectangles need clauses.
    nr=nb=0
    for m in range(1,1<<L):
        take=(G[m]+J>k+D)&(H[m]+J<=k+D)&(G[m]+K<=k+D)
        for n in np.flatnonzero(take):
            f.add(*(-e[i][j] for i in X[m] for j in Y[n]))
            nb+=1
        # An entirely RED rectangle forbids gain(S)+|T|>k or vice versa.
        for g,h,j,z in ((G[m],H[m],B,B-1),(A[m],A[m]-1,J,K)):
            take=(g+j>k)&(h+j<=k)&(g+z<=k)
            for n in np.flatnonzero(take):
                f.add(*(e[i][y] for i in X[m] for y in Y[n]))
                nr+=1
    # Exact red alternating path constraints on the two ends.
    V=list(range(L))+list(range(L,L+R))
    @lru_cache(None)
    def path(i,j,s,rev):
        if j-i+1<s: return -1
        if s==1 or j<L or i>=L: return 1
        red=-e[i][L+R-1-j]
        if rev: return f.gate(path(i+1,j,s,1),red,path(i,j-1,s-1,0))
        return f.gate(path(i,j-1,s,0),red,path(i+1,j,s-1,1))
    for i in V:
        f.add(-path(i,L+R-1,k+1,0)); f.add(-path(0,i,k+1,1))
    return f,e,(nr,nb)
'''
(work/"ends.py").write_text(src2)
exec(src2)
import time
t=time.monotonic()
for k in (11,12):
    result={}
    for l,r in sorted({tuple(sorted((d[0],d[-1]))) for d in deficits(5)}):
        f,e,ncl=end_instance(k,l,r)
        with Solver(name='g4',bootstrap_with=f.cl) as s:
            s.conf_budget(30000)
            res=s.solve_limited()
            result[l,r]=res
            print(k,(l,r),"red/blue rectangle clauses",ncl,"end relaxation",res,
                  "conflicts",s.accum_stats()['conflicts'],flush=True)
    (work/f'endresult{k}.txt').write_text(repr(result))
    print("b=5 full profiles by end relaxation",k,
          Counter(str(result[tuple(sorted((d[0],d[-1])))]) for d in deficits(5)),
          "elapsed",round(time.monotonic()-t,1),flush=True)
```
