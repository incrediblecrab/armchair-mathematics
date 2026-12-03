```python
from pathlib import Path
import tempfile, time
from itertools import product, combinations_with_replacement
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.card import ITotalizer
import sys
work = next(Path(".").glob("balanced532-*/search.py")).resolve().parent
sys.path.insert(0,str(work))
from search import build

# A possible shortcut for the same 3-per-class search: separate the degree
# histograms of cycle-free selections from the average selection histogram.
# Check feasibility by cutting planes, using exact non-Hamiltonian models.
Q = {}
for p in combinations_with_replacement(range(4),4):
    if not 4 <= sum(p) <= 8: continue
    h = [0]*5
    for omit in product(range(3),repeat=4):
        out = sum(a-(b<a) for a,b in zip(p,omit))
        h[min(out,8-out)] += 1
    Q[tuple(h)] = p
print("core profile histogram types",len(Q),flush=True)

problems=[]
for p in [(0,0,0,0),(1,0,0,0),(2,0,0,0),(1,1,0,0)]:
    cnf,edges,nv,_,_=build(2,sum(p),p)
    ls=[[] for _ in range(10)]
    for i,(u,v) in enumerate(edges,1):
        ls[u].append(i); ls[v].append(-i)
    below=[[] for j in range(4)]
    for lits in ls:
        t=ITotalizer(lits=lits,ubound=7,top_id=nv)
        nv=t.top_id; cnf.extend(t.cnf.clauses)
        # ITotalizer outputs are forward-only; use both orientations and
        # exact threshold (all 8 signed inputs), not reverse implications.
        t2=ITotalizer(lits=[-l for l in lits],ubound=7,top_id=nv)
        nv=t2.top_id; cnf.extend(t2.cnf.clauses)
        for j in range(4):
            hi=t.rhs[7-j]; lo=t2.rhs[7-j]
            nv+=1; z=nv
            cnf.extend([[-hi,z],[-lo,z],
                        [-z,-t.rhs[j]],] if False else [[-hi,z],[-lo,z],
                        [-z,-t.rhs[j],-t2.rhs[j]]])
            below[j].append(z)
        t.delete();t2.delete()
    outputs=[]
    for row in below:
        t=ITotalizer(lits=row,ubound=9,top_id=nv)
        nv=t.top_id;cnf.extend(t.cnf.clauses)
        outputs.append(list(t.rhs));t.delete()
    problems.append((p,Solver(name="cadical195",bootstrap_with=cnf),edges,outputs))
H=set()
def hist(model,edges):
    pos=set(model); deg=[0]*10
    for i,(u,v) in enumerate(edges,1): deg[v if i not in pos else u]+=1
    return tuple(Counter(min(a,8-a) for a in deg)[j] for j in range(5))
def record(h):
    if h not in H:
        H.add(h)
        with (work/"nonham-hist.txt").open("a") as f: print(*h,file=f)

for p,s,edges,outs in problems:
    assert s.solve()
    record(hist(s.get_model(),edges))

allh=[h+(10-sum(h),) for h in product(range(11),repeat=4) if sum(h)<=10]
# Nonnegative, monotone penalties. Then upper bounds on cumulative histograms
# suffice to find an obstruction of at most the proposed cost.
start=time.monotonic(); known_impossible=[set() for _ in problems]
for it in range(100):
    dif=np.array([[h[j]-10*q[j]/81 for j in range(4)] for h in sorted(H) for q in Q])
    A=np.vstack([np.column_stack([-dif,np.ones(len(dif))]),
                 [[-1,1,0,0,0],[0,-1,1,0,0],[0,0,-1,1,0]]])
    lp=linprog([0,0,0,0,-1],A_ub=A,b_ub=np.zeros(len(A)),
               bounds=[(0,1)]*4+[(None,None)],method="highs")
    assert lp.success
    w=np.r_[lp.x[:4],0]; gap=lp.x[4]
    worst=max(10*np.dot(w,q)/81 for q in Q)
    print("round",it,"histograms",len(H),"w",w.round(5),"worst",round(worst,6),
          "gap",round(gap,6),flush=True)
    if gap<1e-8: break
    cand=sorted((np.dot(w,h),h,tuple(np.cumsum(h)[:4])) for h in allh
                if np.dot(w,h)<=worst+1e-7)
    found=False; unknown=0
    for _,h,cap in cand:
        for i,(p,s,edges,outs) in enumerate(problems):
            d=sum(p)
            if cap[d]==0: continue
            if any(all(a<=b for a,b in zip(cap,c)) for c in known_impossible[i]): continue
            ass=[-row[k] for row,k in zip(outs,cap) if k<10]
            s.conf_budget(3000)
            ans=s.solve_limited(assumptions=ass)
            if ans is True:
                hh=hist(s.get_model(),edges)
                assert np.dot(w,hh)<=worst+1e-7 and hh not in H
                record(hh); print("negative selection",p,hh,flush=True)
                found=True;break
            if ans is False: known_impossible[i].add(cap)
            else: unknown+=1
        if found or time.monotonic()-start>215: break
    if not found or time.monotonic()-start>215:
        print("stopping, new witness",found,"unknown calls",unknown,
              "budget expired",time.monotonic()-start>215,flush=True);break
print("observed non-Hamiltonian histograms",sorted(H),flush=True)
for _,s,_,_ in problems: s.delete()
```
