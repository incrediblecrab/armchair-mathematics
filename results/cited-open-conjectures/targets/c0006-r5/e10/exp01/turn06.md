```python
from itertools import combinations
from functools import lru_cache
from threading import Timer
from time import monotonic
from math import comb
from pysat.solvers import Solver

# Write g[0],...,g[5] for the six gaps around q1<...<q5.
# In Q+x the AP neighbours of x are all later for ranks 1,2,3
# and all earlier for ranks 4,5,6. The cover rule therefore forces
# the first three gaps to be L and the last three to be R.
# Gap feasibility is downward closed: after deletions preserving Q,
# the restricted cover has size n-5, and avoidance of a blue K6
# implies that every cover has size >= n-5. A new matching therefore
# supplies the five paths even if deletion broke the old ones.

start = monotonic()
@lru_cache(maxsize=10)
def engine(n):
    s = Solver(name="g4")
    add = s.add_clause
    E = {ij:k for k,ij in enumerate(combinations(range(n),2),1)}
    m = len(E)
    # P2,P3 are red paths of 2,3 edges. C,F are the two blue
    # two-edge arms; U,W place those arms about the middle edge.
    for a,b,c in combinations(range(n),3):
        x,y,z = E[a,b],E[b,c],E[a,c]
        add([-x,-y,m+z])
        add([-m-x,-y,2*m+z])
        add([-m-x,-2*m-y,-z])
        add([z,y,3*m+y])
        add([x,z,4*m+z])
        add([-3*m-z,5*m+x])
        add([-4*m-y,6*m+z])
    for z in E.values():
        add([-5*m-z,z,-6*m-z])
    L = [8*m+1+i for i in range(n)]
    R = [8*m+1+n+i for i in range(n)]
    # Selected matching arcs cover each L on the outgoing side and
    # each R on the incoming side, with double coverage prohibited.
    for (i,j),e in E.items():
        w = 7*m+e
        add([-e,L[i],R[j]])
        add([-w,e])
        add([-w,-L[i],-R[j]])
    for i in range(n):
        out = [7*m+E[i,j] for j in range(i+1,n)]
        inc = [7*m+E[j,i] for j in range(i)]
        add([-L[i]]+out)
        add([-R[i]]+inc)
        for group in (out,inc):
            for x,y in combinations(group,2):
                add([-x,-y])
    return s,E,L,R

known_sat = {(0,)*6}
known_bad = set()
unknown = set()
def le(a,b):
    return all(x<=y for x,y in zip(a,b))

def test(g,sec):
    g=tuple(g)
    if any(le(a,g) for a in known_bad):
        return False
    if any(le(g,a) for a in known_sat):
        return True
    if g in unknown or monotonic()-start>=260:
        return None
    ids=[]
    for j,k in enumerate(g):
        ids.extend([j]*k)
        if j<5: ids.append(-1)
    n=len(ids)
    s,E,L,R = engine(n)
    Q=[i for i,t in enumerate(ids) if t==-1]
    ass=[]
    for i,t in enumerate(ids):
        ass.extend([L[i] if 0<=t<3 else -L[i], R[i] if t>=3 else -R[i]])
        if t>=0:
            a,b,c,d,e,f=sorted(Q+[i])
            s.add_clause([E[a,f],E[b,f],E[b,e],E[c,e],E[c,d]])
    timer=Timer(min(sec,max(.05,261+start-monotonic())),s.interrupt)
    timer.daemon=True
    timer.start()
    try:
        ans=s.solve_limited(assumptions=ass,expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        s.clear_interrupt()
    if ans is False:
        known_bad.add(g)
    elif ans is True:
        known_sat.add(g)
        if n==28:
            model=set(s.get_model())
            red={xy for xy,v in E.items() if v in model}
            nr=nb=nt=0
            for a,b,c,d,e,f in combinations(range(n),6):
                nt+=1
                nr+=all(x in red for x in ((a,b),(b,c),(c,d),(d,e),(e,f),(a,f)))
                nb+=all(x not in red for x in ((a,f),(b,f),(b,e),(c,e),(c,d)))
            assert nt==376740 and nr==nb==0
            print("COUNTEREXAMPLE",g,nt,nr,nb,"one-based red edges",
                  [(i+1,j+1) for i,j in sorted(red)],flush=True)
            raise SystemExit
    else:
        unknown.add(g)
    return ans

for j in range(6):
    lo,hi=0,24
    tried=set()
    while hi-lo>1 and monotonic()-start<88:
        opts=[v for v in range(lo+1,hi) if v not in tried]
        if not opts: break
        v=min(opts,key=lambda x:abs(2*x-lo-hi))
        tried.add(v)
        g=[0]*6
        g[j]=v
        ans=test(g,1.3)
        if ans is True: lo=v
        if ans is False: hi=v
    print("single gap",j,"verified feasible",lo,"first excluded",
          hi if hi<24 else None,flush=True)

# Search the two-gap Pareto boundaries. Alternate among all 15 pairs;
# test near equal uncertainty in the projected feasible and excluded sets.
pairs=list(combinations(range(6),2))
def point(i,j,x,y):
    g=[0]*6
    g[i],g[j]=x,y
    return tuple(g)
grids={(i,j):{(x,y):point(i,j,x,y) for x in range(1,23)
              for y in range(1,24-x)} for i,j in pairs}
while monotonic()-start<258:
    did=False
    for i,j in pairs:
        if monotonic()-start>=258: break
        grid=grids[i,j]
        remove=[]
        for xy,g in grid.items():
            if g in unknown or any(le(a,g) for a in known_bad) or any(le(g,a) for a in known_sat):
                remove.append(xy)
        for xy in remove: del grid[xy]
        if not grid: continue
        def score(t):
            x,y=t
            up=sum(a>=x and b>=y for a,b in grid)
            down=sum(a<=x and b<=y for a,b in grid)
            return min(up,down),-abs(x-y),-x-y
        xy=max(grid,key=score)
        test(grid.pop(xy),.85)
        did=True
    if not did: break

bad=sorted(g for g in known_bad if not any(a!=g and le(a,g) for a in known_bad))
print("minimal certified excluded gap vectors",bad,flush=True)
print("SAT/UNSAT/unknown calls (including empty SAT seed)",
      len(known_sat),len(known_bad),len(unknown),flush=True)
bounds=[(tuple((j,v) for j,v in enumerate(a) if v)) for a in bad]
def gaps():
    for cuts in combinations(range(28),5):
        yield tuple(b-a-1 for a,b in zip((-1,)+cuts,cuts+(28,)))
remaining=sum(not any(all(g[j]>=v for j,v in constraint) for constraint in bounds)
              for g in gaps())
print("28-vertex Q placements not excluded:",remaining,"of",comb(28,5),flush=True)
```
