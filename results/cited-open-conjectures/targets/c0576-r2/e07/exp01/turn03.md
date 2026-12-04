```python
from pathlib import Path
import sys, time, importlib.util, shutil
p=Path("fano_kv_mnotnsc8").resolve()
sys.path.insert(0,str(p))
from model import *
(p/"branches.py").write_text(r'''
from model import *
# Codes: S = one heavy, P = spanning pair, C = a pair in its unique containing hyperplane.
branches=[("S",s,s) for s in sing]+[("P",s,s) for s in span]
for pair in reps([(x,y) for x,y in combinations(R,2) if cl[x|y]!=E]):
 h=cl[pair[0]|pair[1]]
 branches.append(("C",pair,tuple(r for r in R if sub(r,h))))
def make(a,allowed,required,fix=None,hmax=None):
 m=model(a,allowed,required,fix,hmax)
 z=m.z
 # Cover differences must also be nonnegative when both endpoints are variable.
 for A,B,mid,atoms in I:
  if not mid: m.row(z[B]-z[A],0)
 # Redundant two-flat packing cuts strengthen fractional height selectors.
 for x,y,i,j in P:
  if rk[x]>=3 and rk[y]>=3: m.row(z[j]+z[i]-z[x]-z[y],0)
 return m
''')
from branches import *
print("orbits",Counter(b[0] for b in branches),"container pairs",
      [(tuple(lab(x) for x in s), lab(cl[s[0]|s[1]])) for t,s,_ in branches if t=="C"])
print("available", {n:bool(importlib.util.find_spec(n)) for n in ('pysat','z3','swiglpk','pyscipopt','ortools','highspy')},
      {n:shutil.which(n) for n in ('z3','scip','qsopt_ex','soplex')},flush=True)
cases=[(t,s,al) for t,s,al in branches if t=='S']
cases += [next(b for b in branches if b[0]=='P')]
cases += [next(b for b in branches if b[0]=='C' and cl[b[1][0]|b[1][1]]==h) for h in containers]
for a in (6,8):
 for t,s,al in cases:
  start=time.monotonic()
  try:
   m=make(a,al,s)
   sol=m.solve(12)
   print(a,t,tuple(lab(x) for x in s),len(m.it),sol.status,sol.message.split(' (')[0],
         getattr(sol,"mip_node_count",None),round(time.monotonic()-start,2),flush=True)
   if sol.x is not None:
    print("heights",[(lab(x),round(sum(v*(1 if i==-1 else sol.x[i]) for i,v in m.z[x].items()))) for x in R+H
                     if sum(v*(1 if i==-1 else sol.x[i]) for i,v in m.z[x].items())>.5],flush=True)
  except Impossible:
   print(a,t,tuple(lab(x) for x in s),"integer interval/score presolve infeasible",flush=True)
```
