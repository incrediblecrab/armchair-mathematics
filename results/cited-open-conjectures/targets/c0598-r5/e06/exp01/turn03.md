```python
from domc6_exp_lib import *
from pysat.solvers import Solver
from time import monotonic

def local_consistency(g, C, r):
    gm=Game(g)
    T,h=gm.solve()
    n=len(g)
    E=relations(g,gm.M,1)
    F=relations(g,gm.M,0)
    L=len(E)
    missing=[(i,j) for i in range(L) for j in range(i)
             if not ((E[i]|F[i])>>j)&1]
    # One variable per present type, one per retained safe state.
    # A true state requires some retained legal reply to EVERY cop move.
    # Factor repeated disjunctions over the same destination and reply set.
    solver=Solver(name="g4")
    for i,j in missing:
        solver.add_clause([-1-i,-1-j])
    uid=L
    states=[]
    for t in T:
        row={}
        for j in bits(t):
            uid+=1
            row[j]=uid
            if j>=n:
                solver.add_clause([-uid,1+j-n])
        states.append(row)
        solver.add_clause(list(row.values()))
    if r not in states[gm.ix[C]]:
        solver.delete()
        return len(gm.M),len(missing),h,"target removed",()
    solver.add_clause([states[gm.ix[C]][r]])
    incoming=[[] for _ in T]
    for i,ds in enumerate(gm.moves):
        for d in ds: incoming[d].append(i)
    for d,cs in enumerate(incoming):
        cache={}
        for i in cs:
            for j,s in states[i].items():
                q=gm.adj[j]&T[d]
                v=cache.get(q)
                if v is None:
                    uid+=1
                    v=cache[q]=uid
                    solver.add_clause([-v]+[states[d][k] for k in bits(q)])
                solver.add_clause([-s,v])
    sat=solver.solve()
    model=set(solver.get_model() or ())
    solver.delete()
    return L,len(missing),h,("SAT" if sat else "UNSAT"),tuple(m for i,m in enumerate(gm.M,1) if i in model)

D=(0,1,3)
for m in (None,164,212,228,244):
    g=base if m is None else add(base,m)
    C,r=(B,7) if m is None else (D,8)
    t=monotonic()
    sz,missing,h,ans,types=local_consistency(g,C,r)
    print("added",m,"outside types",sz,"impossible co-occurrences",missing,
          "fixed point",h,"global type selection",ans,"selected types",len(types),
          "seconds",round(monotonic()-t,2),flush=True)

for m in (164,228,244):
    g=add(base,m)
    gm=Game(g)
    T,_=gm.solve()
    _,D2,opts=gm.challenges(D,8,T)[0]
    for z in opts:
        H=add(g,z)
        hh=Game(H)
        U,h=hh.solve()
        survives=bool(U[hh.ix[D2]]&(1<<9))
        nxt=hh.challenges(D2,9,U)
        print("branch",(m,z),"cop destination",D2,"types",len(hh.M),
              "T",h,"openings",sum(map(bool,U)),"state survives",survives,
              "next outside challenge",nxt[:1],flush=True)
```
