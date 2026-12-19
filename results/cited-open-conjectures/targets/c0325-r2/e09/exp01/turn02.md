```python
import gzip, json, os, time, tempfile
from collections import Counter, defaultdict
from itertools import combinations
from threading import Timer
import numpy as np
from pysat.solvers import Solver

with gzip.open("/tmp/h4-pivot-txcbbbf5.json.gz","rt") as f:
    cnf,_,roots,k,local = json.load(f)
assert k == 3 and local
p,t = 147481,83185
V = np.array([[(a+b*t)%p for a,b in v] for v in roots],dtype=np.int64)
def proj(v):
    v = np.asarray(v,dtype=np.int64)%p
    return tuple(map(int,v*pow(int(v[np.flatnonzero(v)[0]]),-1,p)%p))
idx = {proj(v):i for i,v in enumerate(V)}
stab = []
for r in V:
    dots = ((V@r%p)*pow(2,-1,p))%p
    g = tuple(idx[proj(v)] for v in (V-dots[:,None]*r)%p)
    if g[0]==0:
        stab.append(g)
ij = list(combinations(range(4),2))
def wedge(u,v):
    return proj([u[a]*v[b]-u[b]*v[a] for a,b in ij])
lines = defaultdict(set)
for i,j in combinations(range(60),2):
    lines[wedge(V[i],V[j])].update((i,j))
L = sorted(tuple(sorted(F)) for F in lines.values())
assert len(L)==722
def x(i,c):
    return 3*(i-1)+c+1

# In either top-defect branch there are >=2 selected members of each
# nonpivot color. A same-color pair spans a line NOT through the pivot
# (the trace map is injective). Some other color witnesses that line.
# Fix the pair's color to 0 and its witness's color to 1.
flags = {(a,b,w) for F in L if 0 not in F and len(F)>=3
         for a,b in combinations(F,2) for w in F if w!=a and w!=b}
reps = []
while flags:
    root = min(flags)
    orbit,todo = {root},[root]
    while todo:
        a,b,w = todo.pop()
        for g in stab:
            q = (min(g[a],g[b]),max(g[a],g[b]),g[w])
            if q not in orbit:
                orbit.add(q)
                todo.append(q)
    assert orbit<=flags
    flags.difference_update(orbit)
    reps.append((root,len(orbit)))

# Direct line consequences of the original singleton clauses.
for F in L:
    if 0 in F or len(F)<3:
        continue
    for a,b in combinations(F,2):
        for c in range(3):
            cnf.append([-x(a,c),-x(b,c)]+
                       [x(w,d) for w in F if w not in (a,b)
                        for d in range(3) if d!=c])

print("flag orbit count, size histogram:",len(reps),
      sorted(Counter(n for _,n in reps).items()),flush=True)
start = time.monotonic()
pending = []
verdicts = Counter()
with Solver(name="g4",bootstrap_with=cnf) as s:
    for j,((a,b,w),n) in enumerate(reps):
        budget = min(5.0,max(0.1,(240-(time.monotonic()-start))/(len(reps)-j)))
        timer = Timer(budget,s.interrupt)
        timer.start()
        try:
            ans = s.solve_limited(assumptions=[x(a,0),x(b,0),x(w,1)],
                                  expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            s.clear_interrupt()
        verdicts[str(ans)] += 1
        if ans is None:
            pending.append((a,b,w))
        if ans is True:
            model = set(s.get_model())
            blocks = [[0]]+[[i for i in range(1,60) if x(i,c) in model]
                            for c in range(3)]
            print("SAT flag",a,b,w,"blocks",blocks,
                  "normals",[[roots[i] for i in B] for B in blocks],flush=True)
            break
print("exact orbit outcomes:",dict(verdicts),"unknown flags:",pending,
      "seconds:",round(time.monotonic()-start,2),flush=True)
if pending:
    with tempfile.NamedTemporaryFile(prefix="h4-local-flags-",suffix=".json.gz",
                                     delete=False) as f:
        with gzip.GzipFile(fileobj=f,mode="wb") as z:
            z.write(json.dumps([cnf,pending,roots]).encode())
        print("restart:",f.name,flush=True)
```
