```python
from shutil import which
print("compiler",which("g++"))
import numpy as np
from itertools import permutations
from collections import Counter
from math import comb
r=9
perms=[]
for p in permutations(range(r)):
 D=[i for i in range(r-1) if p[i]>p[i+1]]
 if 0 in D or any(b==a+1 for a,b in zip(D,D[1:])): continue
 perms.append((p,len(D)))
P=np.array([p for p,k in perms],dtype=np.int8); ks=np.array([k for p,k in perms])
pairs=[(i,j) for i in range(r) for j in range(i+1,r)]
I=np.array([P.argsort(axis=1)[:,i]>P.argsort(axis=1)[:,j] for i,j in pairs],dtype=np.int8)
print(len(P),flush=True)
rng=np.random.default_rng(42)
best=(10,None); done=set()
for trial in range(5000):
 anc=[set()];codes=[()]
 for j in range(1,r):
  p=int(rng.integers(-1,j))
  anc.append(set() if p<0 else (anc[p]|{p}))
 parents=[max(s,default=-1) for s in anc]
 def rep(p):return tuple(sorted(rep(i) for i in range(r) if parents[i]==p))
 code=rep(-1)
 if code in done:continue
 done.add(code)
 inv=np.sum(I[[k for k,(i,j) in enumerate(pairs) if i in anc[j]]],axis=0,dtype=np.int16)
 for q in (2,7,101,float('inf')):
  g=np.bincount(ks,weights=(1./q)**inv)
  roots=np.roots(np.trim_zeros(g,'b')[::-1])
  if any(abs(x.imag/x)>1e-5 for x in roots):
   print("FOUND",parents,q,g,roots,flush=True);raise SystemExit
  if len(roots)>=2:
   v=min(abs(roots[i]/roots[j]-1) for i in range(len(roots)) for j in range(i))
   if v<best[0]:best=v,(parents,q,g,roots)
print(len(done),best)
```
