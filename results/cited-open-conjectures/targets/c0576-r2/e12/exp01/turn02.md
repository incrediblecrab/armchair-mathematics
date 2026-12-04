```python
from slice8 import *
for n in [2,3,4]:
    t=next(t for t in cuts if len(t)==n)
    print("sample cut",[(bits(f),v) for f,v in t])
print("cut types",Counter(tuple(sorted((rk[f],w) for f,w in t)) for t in cuts))
print("gap2",Counter((rk[p],rk[b],len(gs)) for (p,b),gs in inter.items() if rk[b]-rk[p]==2))
print("nontrivial intervals",Counter((rk[p],rk[b]) for p,b in inter if rk[b]-rk[p]>=2))
for l in (3,129):
    print("line",l,"cuts with this line coefficient",
          Counter(tuple(sorted((rk[f],w) for f,w in t)) for t in cuts if l in dict(t)))
print("hypers",H)
import importlib.util
print("solvers",[(s,importlib.util.find_spec(s) is not None) for s in ["z3","pysat","ortools","highspy","pyscipopt","swiglpk","cdd"]])
import os
print("files",os.listdir(".")[:50])
```
