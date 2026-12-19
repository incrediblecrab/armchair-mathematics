```python
from itertools import combinations, pairwise
from math import comb
from pysat.solvers import Solver
import time

n = 25
V = range(n)
E = list(combinations(V, 2))
ix = {e:i for i,e in enumerate(E,1)}
neg = [[-ix[e] for e in combinations(S,2)] for S in combinations(V,5)]
path = (0,5,1,4,2,3)
pos = [[ix[tuple(sorted((S[i],S[j])))] for i,j in pairwise(path)]
       for S in combinations(V,6)]
# Compact equivalent encoding of the positive clauses.  A level-h edge
# ends a blue h-edge nested alternating walk beginning at its outer edge.
def levels():
    C = []
    last = 300
    prev = {e:-v for e,v in ix.items()}
    for h in range(2,6):
        cur = {}
        for i,j in E:
            pred = ([prev[a,j] for a in range(i) if (a,j) in prev] if h%2==0
                    else [prev[i,b] for b in range(j+1,n) if (i,b) in prev])
            if not pred:
                continue
            if h < 5:
                last += 1
                cur[i,j] = last
            tail = [ix[i,j]] + ([last] if h<5 else [])
            C.extend([[-p]+tail for p in pred])
        prev = cur
    return C
F = neg + levels()
def inspect(model):
    red = {e for e,v in ix.items() if model[v-1]>0}
    badk = sum(all(e in red for e in combinations(S,2)) for S in combinations(V,5))
    badp = sum(all(tuple(sorted((S[i],S[j]))) not in red for i,j in pairwise(path))
               for S in combinations(V,6))
    print("MODEL",hex(sum(1<<(ix[e]-1) for e in red)),badk,badp,flush=True)
    assert badk==badp==0
    return True

# Look for a 25-vertex model (which would directly rule out the claimed
# upper bound). Periodicity and bandwidth here restrict model search only.
def band_period(d,p,budget):
    C = [[v] for (a,b),v in ix.items() if b-a>d]
    for (a,b),v in ix.items():
        if b+p<n and b-a<=d:
            w = ix[a+p,b+p]
            C.extend(([-v,w],[v,-w]))
    with Solver(name='cadical195',bootstrap_with=C+F) as s:
        s.conf_budget(budget)
        t=time.monotonic()
        r=s.solve_limited()
        print("band,period,result,seconds:",d,p,r,round(time.monotonic()-t,2),flush=True)
        return inspect(s.get_model()) if r is True else False
found = False
t0 = time.monotonic()
for d,p in ([(24,p) for p in range(1,14)] +
            [(d,25) for d in range(6,17)]):
    if time.monotonic()-t0>180: break
    if band_period(d,p,20000):
        found=True
        break
if not found:
    print("Unrestricted compact encoding, clauses:",len(F),flush=True)
    with Solver(name='cadical195',bootstrap_with=F,with_proof=True) as s:
        s.conf_budget(50000)
        r=s.solve_limited()
        print("unrestricted status:",r,s.accum_stats(),flush=True)
        if r is True:
            inspect(s.get_model())
        elif r is False:
            pr=s.get_proof()
            print("proof lines, end:",len(pr),pr[-1:])
```
