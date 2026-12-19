```python
from pathlib import Path
from fractions import Fraction
from functools import lru_cache
from collections import Counter
from math import lcm
import numpy as np
from scipy.optimize import linprog

data = np.load(Path("fano2sum_91z28stc") / "scan.npz")
params, V, X = (data[k] for k in ("params","V","X"))
idx = np.flatnonzero(data["ok"] & (V > 0))
h = data["heights"][:,idx].astype(np.int64)
flats, ranks = data["flats"].tolist(), data["ranks"].tolist()
m = params[idx,:9]
mixed = (m==1).any(1) & (m==2).any(1)
assert len(idx)==340 and mixed.sum()==128 and min(X[idx])>=0

def integerize(values):
    q = [Fraction(float(t)).limit_denominator(100000) for t in values]
    d = lcm(*(x.denominator for x in q))
    return d, tuple(int(d*x) for x in q)

@lru_cache(None)
def cover(n, constraints):
    # Minimum residual atom mass. Certify the optimum from BOTH sides;
    # no floating-point comparison decides any interval.
    if not constraints:
        return 1, (0,)*n, 1, ()
    mat = [[(mask>>j)&1 for j in range(n)] for mask,b in constraints]
    rhs = [b for mask,b in constraints]
    res = linprog(np.ones(n), A_ub=-np.array(mat), b_ub=-np.array(rhs),
                  bounds=(0,None), method="highs")
    assert res.success, res.message
    d,p = integerize(res.x)
    e,y = integerize(-res.ineqlin.marginals)
    assert min(p)>=0 and min(y)>=0
    assert all(sum(a*t for a,t in zip(row,p))>=d*b for row,b in zip(mat,rhs))
    assert all(sum(row[j]*t for row,t in zip(mat,y))<=e for j in range(n))
    assert e*sum(p)==d*sum(b*t for b,t in zip(rhs,y))
    return d,p,e,y

alive = np.ones(len(idx),dtype=bool)
denom = [1]*len(idx)
intervals = Counter()
rejections = Counter()
firstfail = {}
for gap in range(1,6):
    for u,U in enumerate(flats):
        for g,G in enumerate(flats):
            if ranks[g]-ranks[u]!=gap or U&G!=U:
                continue
            intervals[gap]+=1
            if gap==1:
                continue  # no intermediate constraints, just assign the prescribed total
            mid = [j for j,S in enumerate(flats) if j not in (u,g) and U&S==U and S&G==S]
            atoms = [a for a in mid if ranks[a]==ranks[u]+1]
            other = [s for s in mid if ranks[s]>ranks[u]+1]
            blocks = [flats[a]^U for a in atoms]
            assert sum(b.bit_count() for b in blocks)==(G^U).bit_count()
            assert sum(blocks)==(G^U)
            base = h[atoms]-h[u]
            budget = h[g]-h[u]-base.sum(0)
            rows = [[int(flats[a]&flats[s]==flats[a]) for a in atoms] for s in other]
            masks = [sum(k<<j for j,k in enumerate(row)) for row in rows]
            assert all(sum(b for k,b in zip(row,blocks) if k)==flats[s]^U
                       for row,s in zip(rows,other))
            residual = (h[other]-h[u]-np.asarray(rows,dtype=np.int64)@base
                        if other else np.empty((0,len(idx)),dtype=np.int64))
            for i in np.flatnonzero(alive):
                budget_i = int(budget[i])
                cert = None
                if budget_i<0:
                    cert = ("atom minima exceed total by",-budget_i)
                else:
                    pos = np.flatnonzero(residual[:,i]>0)
                    constraints = tuple((masks[k],int(residual[k,i])) for k in pos)
                    d,p,e,y = cover(len(atoms),constraints)
                    if sum(p)>d*budget_i:
                        dual = [(flats[other[k]],str(Fraction(t,e))) for k,t in zip(pos,y) if t]
                        cert = ("residual budget",budget_i,"minimum",str(Fraction(sum(p),d)),
                                "dual (flat bitmask,multiplier)",dual)
                    else:
                        # Add all slack to any one atom. Place each atom's total
                        # on its least element to get an element-weight witness.
                        denom[i] = lcm(denom[i],d)
                if cert is not None:
                    alive[i] = False
                    rejections[gap]+=1
                    firstfail[i]=(U,G,cert)

print("strict intervals by relative rank:",sorted(intervals.items()),
      "first rejections of rank-two survivors:",sorted(rejections.items()))
print("certified residual LPs:",cover.cache_info())
print("all big-nef:",int(alive.sum()),"negative:",int((X[idx[alive]]<0).sum()),
      "Euler-zero:",int((X[idx[alive]]==0).sum()))
print("unequal-positive big-nef:",int((alive&mixed).sum()))
for v in range(2,6):
    out=[]
    for w in range(3):
        ii = np.flatnonzero(alive & mixed & (params[idx,-2]==v) & (params[idx,-1]==w))
        out.append((len(ii),int(X[idx[ii]].min()) if len(ii) else None))
    print("v",v,"(count,min chi) by w:",out)
ii = np.flatnonzero(alive & mixed)
if len(ii):
    mn = X[idx[ii]].min()
    best = [i for i in ii if X[idx[i]]==mn]
    print("mixed minimum",int(mn),"number attaining",len(best))
    for i in best[:5]:
        j=idx[i]
        print("m row-major,v,w:",params[j].tolist(),"V,chi:",int(V[j]),int(X[j]),
              "common interval witness denominator:",denom[i])
near = np.flatnonzero(mixed & ~alive & (X[idx]==19))
if len(near):
    i=near[0]
    print("rejected sieve minimizer:",params[idx[i]].tolist(),"failing interval:",firstfail[i])
```
