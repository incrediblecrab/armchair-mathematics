```python
import itertools as it
import math
import time
from functools import lru_cache

import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint

# Search arbitrary odd block-symmetric truth tables, not just disjoint DNFs.
# Integer weights w give an exact win test: (sum w_i b_i)^2 > max_S sum_{i in S} w_i^2.
def K(n,j,s):
    return sum((-1)**k*math.comb(j,k)*math.comb(n-j,s-k)
               for k in range(max(0,s+j-n),min(j,s)+1))

@lru_cache(None)
def instance(ns):
    layers = list(it.product(*(range(n+1) for n in ns)))
    half = [j for j in layers if j < tuple(n-h for n,h in zip(ns,j))]
    assert 2*len(half)==len(layers)
    deg = [s for s in layers if sum(s)%2]
    # Numerator for a single fixed monomial: sum over inputs in layer j.
    A = np.array([[2*math.prod(K(n,t,h) for n,t,h in zip(ns,s,j))
                   for j in half] for s in deg],dtype=np.int64)
    sing = [deg.index(tuple(int(i==k) for k in range(len(ns)))) for i in range(len(ns))]
    B = np.array(ns)[:,None]*A[sing]
    return np.array(deg), A, B, half

rng = np.random.default_rng(1405)
tasks = []
for a in range(1,11):
    for b in range(a,16):
        if a%2 or b%2:
            for w in [(1,1),(3,2),(2,3),(2,1),(1,2),(3,1),(1,3)]:
                tasks.append(((a,b),w))
for a in range(2,7):
    for b in range(a,9):
        for w in [(1,1,1),(2,1,1),(3,2,2),(1,2,2),(2,2,1),(2,1,2),
                  (3,2,1),(3,1,2),(1,3,2),(3,3,2),(4,3,2)]:
            tasks.append(((1,a,b),w))
rng.shuffle(tasks)
tasks.sort(key=lambda t: 0 if 8<=sum(t[0])<=16 else 1)

start = time.monotonic()
calls = skips = done = stopped = 0
best = (0,None)
wins = []
for ns,wt in tasks:
    if time.monotonic()-start>235 or wins: break
    deg,A,B,half = instance(ns)
    w = np.array(wt)
    c = w@B
    load = deg@(w*w)
    levels = sorted(set(map(int,load)))
    den = 1<<sum(ns)
    m = len(c)
    bounds = Bounds(np.zeros(m),np.ones(m))
    cap = int(np.abs(c).sum())**2
    while True:
        possible = [d for d in levels if d*den*den<cap]
        if not possible:
            done+=1
            break
        d = max(possible)
        E = A[load>d]
        # table signs are 2*x-1; rescale constraint rows only for the solver.
        F = E/np.maximum(np.abs(E).max(axis=1,keepdims=True),1) if len(E) else E
        rhs = F.sum(axis=1)*0.5
        constraint = LinearConstraint(F,rhs,rhs)
        obj = -c/max(1,np.abs(c).max())
        lp = milp(obj,bounds=bounds,constraints=constraint)
        if lp.status==2:
            done+=1
            break
        if lp.status!=0:
            stopped+=1
            break
        lpmax = -2*lp.fun*max(1,np.abs(c).max())-c.sum()
        # This skip is only numerical search pruning, not a proof of exclusion.
        if (lpmax+1e-5)**2 < d*den*den:
            cap = math.ceil((lpmax+1e-5)**2)
            skips+=1
            continue
        sol = milp(obj,integrality=np.ones(m),bounds=bounds,constraints=constraint,
                   options={'time_limit':0.65,'mip_rel_gap':0.0})
        calls+=1
        if sol.x is not None:
            signs = 2*np.rint(sol.x).astype(np.int64)-1
            wal = A@signs
            actual = int(load[wal!=0].max())
            num = int(c@signs)
            score = num/(den*math.sqrt(actual))
            rec = (ns,wt,num,den,actual,''.join('+' if s>0 else '-' for s in signs))
            if num*num>actual*den*den and num>0: wins.append(rec)
            if np.count_nonzero(B@signs)>1 and score>best[0]: best = (score,rec)
        if sol.status==2:
            done+=1
            break
        if sol.status!=0 or actual>d:
            stopped+=1
            break
        cap = num*num
        if wins: break
print("Weight/shape searches exhausted (numerical pruning):",done,
      "interrupted:",stopped,"integer solves:",calls,"LP skips:",skips)
print("Best checked with multiple active groups:",best)
print("Exact weighted wins:",wins)
```
