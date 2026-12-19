```python
import os, runpy, time
path="/tmp/root6_z9lrp1mt/search.py"
g=runpy.run_path(path)
upgrade=r'''
from pysat.solvers import Cadical195
OldSearch=Search
class Strong(OldSearch):
    def __init__(self,n,pre="root"):
        super().__init__(n)
        E=self.E
        # Among permutations fixing the ordered root masks, maximize the
        # upper triangle lexicographically. Swapping any tied pair must not improve it.
        for i,j in combinations(range(6,n),2):
            pref=1
            cols=list(reversed(range(6)))+[h for h in range(6,n) if h not in (i,j)]
            for h in cols:
                a,b=E[i][h],E[j][h]
                self.clause([-pref,a,-b])
                if h!=cols[-1]:
                    p=self.var()
                    self.clause([-pref,-a,-b,p]); self.clause([-pref,a,b,p]); pref=p
        if pre!="lazy":
            for C in combinations(self.V,3):
                self.nondom(C)
        if pre=="root":
            for C in combinations_with_replacement(range(6),3):
                W=self.opening(C)
                legal={frozenset(ds) for ds in product(*[
                    [h for h in range(6) if E[c][h]==1] for c in C])}
                maximal=[D for D in legal if not any(D<Q for Q in legal) and not D.issubset(C)]
                for r,v in W.items():
                    for D in maximal:
                        self.clause([-v,self.escape(tuple(sorted(D)),r)])
'''
extpath=os.path.join(os.path.dirname(path),"strong.py")
with open(extpath,"w") as f: f.write(upgrade)
g["Minisat22"]=__import__("pysat.solvers",fromlist=["Cadical195"]).Cadical195
# run_path's returned dict need not be the same object as __globals__.
ns=g["Search"].__init__.__globals__
ns["Minisat22"]=g["Minisat22"]
exec(upgrade,ns)
for n,secs,mode in [(13,12,"root"),(14,45,"root"),(15,55,"root"),
                    (16,45,"root"),(19,43,"root"),(22,45,"root")]:
    t=time.monotonic()
    q=ns["Strong"](n,mode)
    try:
        status,best=q.run(secs)
        print(n,mode,status,round(time.monotonic()-t,2),dict(q.st),"distinct/free",
              len(q.seen),len(q.freegraphs),"openings/rules",len(q.open),len(q.rules),
              "sample",best,flush=True)
        if status=="SURVIVOR": break
    finally: q.s.delete()
```

