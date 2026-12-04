```python
from pathlib import Path
from itertools import combinations
import importlib.util, sys, time
p = Path("/tmp/twohole_s6q0iu1z/twohole.py")
spec = importlib.util.spec_from_file_location("twohole", p)
th = importlib.util.module_from_spec(spec)
sys.modules["twohole"] = th
spec.loader.exec_module(th)

upgrade = r'''
from twohole import Search, bits
from itertools import combinations

class Tight(Search):
    def __init__(self,n,h):
        super().__init__(n,h)
        E=self.E
        base=5+h
        for x in range(base,n-1):
            order=[i for i in range(n) if i not in (x,x+1)]
            self.lex([E[i][x] for i in order],[E[i][x+1] for i in order])
        # Every initial triple needs a start outside all three closed neighborhoods.
        for a,b,c in combinations(range(n),3):
            self.add(*(self.AND([self.safe[a,b][r],-E[c][r]])
                       for r in range(n) if r not in (a,b,c)))
        # Short clauses forbidding realizable, explicitly ordered induced P6s.
        # Constants on the cycles and at the two guards simplify the clauses.
        limits=(10,7,5)
        cuts=set()
        def visit(q,L,extra):
            if len(q)==6:
                if q[0]<q[-1]:
                    cuts.add(tuple(sorted(L)))
                return
            for y in range(n):
                t=extra+(y>=base)
                if t>2 or y in q: continue
                new=L.copy()
                for j,x in enumerate(q):
                    d=-E[x][y] if j==len(q)-1 else E[x][y]
                    if d==1: break
                    if d!=-1: new.append(d)
                else:
                    if len(new)<=limits[t]:
                        visit(q+(y,),new,t)
        visit((),[],0)
        short=set()
        for cut in sorted(cuts,key=lambda c:(len(c),c)):
            if any(tuple(s) in short for j in range(1,min(4,len(c)))
                   for s in combinations(cut,j)): continue
            self.s.add_clause(list(cut))
            if len(cut)<=3: short.add(cut)
            self.cnt["initial_path_cuts"]+=1
'''
(p.parent/"tight.py").write_text(upgrade)
exec(compile(upgrade,str(p.parent/"tight.py"),"exec"))
deadline=time.monotonic()+272
jobs=[(n,h) for n in (14,15,16,17) for h in (4,5,6)]
for n,h in jobs:
    left=deadline-time.monotonic()
    if left<9: break
    t=time.monotonic()
    obj=Tight(n,h)
    status=obj.run(max(1,min({14:16,15:26,16:40,17:40}[n],deadline-time.monotonic())))
    print("order",n,"witness",h,status,dict(obj.cnt),
          "seconds",round(time.monotonic()-t,2),flush=True)
    obj.s.delete()
    if status=="FOUND": break
```
