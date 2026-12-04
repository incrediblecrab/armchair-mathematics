```python
from pathlib import Path
import sys, time
from math import comb
from collections import Counter
import numpy as np

work = Path("/tmp/iu13_1wnygfle")
sys.path.insert(0, str(work))
import engine as e

start = time.monotonic()
N = (8192, 4760, 2186, 756, 184, 28)
cases = []
for q in range(2, 149):  # Turn 1 certified no survivors above 148.
    for p in range(2, q+1):
        W = sum(v*comb(p+q,j) for j,v in enumerate(N))
        P = e.P(p,q)
        if W > P:
            cases.append((p,q,P,W))
assert len(cases) == 7622
pvec,qvec,Pvec,best = np.array(cases,dtype=np.int64).T.copy()
with np.load(work/"graph.npz") as data:
    ab = [tuple(map(int,row)) for row in data["ab"]]
    mult = data["mult"].astype(np.int64)
terms = [(r,d-r) for d in range(6) for r in range(d+1)]

def C(t,j):
    return comb(t,j) if 0 <= j <= t else 0

def mask(x):
    return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")

def evaluate(x,y,coeff):
    out = np.zeros_like(Pvec)
    ix = np.flatnonzero((pvec >= x) & (qvec >= y))
    for k in ix:
        p,q = int(pvec[k]),int(qvec[k])
        out[k] = sum(v*C(p-x,r)*C(q-y,s) for (r,s),v in zip(terms,coeff))
    return ix,out[ix]

# Vandermonde expands each class weight at (p,q) into 21 nonnegative
# binomial multiples of the finite-difference class weights at (x,y).
# A separate integer conflict-clique cover for each of the 21 coefficients
# therefore gives one reusable polynomial upper bound on the entire quadrant.
anchors = [(2,2),(2,7),(5,5),(5,12),(9,9),(8,23),(14,18),
           (17,35),(27,27),(36,55),(55,55),(2,18),(3,4),(4,7)]
certs = []
for x,y in anchors:
    if time.monotonic()-start > 210:
        break
    if not np.any((best>Pvec)&(pvec>=x)&(qvec>=y)):
        continue
    vi,rows,_ = e.load(x,y,"wdeg",0)
    assert len(vi)==len(mult)
    mm = mult[vi]
    coeff = []
    for r,s in terms:
        w = mm @ np.array([C(x,a-r)*C(y,b-s) for a,b in ab],dtype=np.int64)
        ub,_ = e.cover(rows,w.tolist(),mask(w>0))
        coeff.append(ub)
    for X,Y,cc in [(x,y,coeff),(y,x,[coeff[terms.index((s,r))] for r,s in terms])]:
        ix,ub = evaluate(X,Y,cc)
        best[ix] = np.minimum(best[ix],ub)
    certs.append((x,y,coeff))
    print("anchor",(x,y),"constant cover/P",coeff[0],e.P(x,y),
          "still open",int(sum(best>Pvec)),"sec",round(time.monotonic()-start,1),flush=True)
    del rows

np.savez(work/"poly.npz",cases=cases,best=best,
         anchors=[(x,y) for x,y,_ in certs],coeff=[cc for _,_,cc in certs],terms=terms)
left = [(int(p),int(q),int(P),int(b)) for p,q,P,b in zip(pvec,qvec,Pvec,best) if b>P]
print("Open by q band:",sorted(Counter((q//10)*10 for p,q,P,b in left).items()))
print("First open cases (p,q,P,UB):",left[:30])
print("Largest open q:",max((q for p,q,P,b in left),default=None))
print("Largest open p:",max((p for p,q,P,b in left),default=None))
print("Priority:",[z for z in left if z[:2] in {(2,2),(2,3),(2,4),(3,3)}])
```
