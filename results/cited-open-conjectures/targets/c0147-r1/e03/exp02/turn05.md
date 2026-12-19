```python
from collections import Counter, defaultdict
from itertools import combinations
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
import sympy as sp

# Seek an all-r k=3 certificate, not an extrapolation from r<=240.
# Write the exact numerator from turn 4 as a positive sum of shifted
# products of four denominator factors. After cancellation every
# resulting rational function has nonnegative Taylor coefficients.
R = {}
for t,start,vals in [
    (0,0,[1,2,3,4,4,3,2,1]),
    (1,3,[-1,-3,-4,-4,-4,-4,-3,-1]),
    (2,5,[-2,-7,-11,-12,-10,-10,-12,-11,-7,-2]),
    (3,6,[1,3,5,7,13,25,34,34,25,13,7,5,3,1]),
    (4,11,[-2,-7,-11,-12,-10,-10,-12,-11,-7,-2]),
    (5,15,[-1,-3,-4,-4,-4,-4,-3,-1]),
    (6,18,[1,2,3,4,4,3,2,1])]:
    for j,c in enumerate(vals):
        R[t,start+j] = c
pool = (0,1,1,2,2,3,3,4,4,5,5,6)
masks = sorted(set(combinations(pool,4)))
def polynomial(mask):
    a = {(0,0):1}
    for i in mask:
        b = Counter(a)
        for (t,j),v in a.items():
            b[t+1,j+i] -= v
        a = b
    return {k:v for k,v in a.items() if v}
pieces = {m:polynomial(m) for m in masks}

def attempt(palette):
    columns = []
    ri,ci,va = [],[],[]
    keys = {k:i for i,k in enumerate(R)}
    for mask in palette:
        for t in range(3):
            for d in range(6*t+8):
                if t==2 and not 18<=d+sum(mask)<=25:
                    continue
                ci0 = len(columns)
                columns.append((mask,t,d))
                for (u,e),v in pieces[mask].items():
                    key = (t+u,d+e)
                    ri.append(keys.setdefault(key,len(keys)))
                    ci.append(ci0)
                    va.append(v)
    A = coo_matrix((va,(ri,ci)),shape=(len(keys),len(columns))).tocsc()
    b = np.array([R.get(k,0) for k in keys],dtype=np.int64)
    cost = np.array([sum(abs(i-3) for i in m)**2 + (sum(m)-12)**2
                     for m,t,d in columns],dtype=float)
    res = linprog(cost,A_eq=A,b_eq=b,bounds=(0,None),method="highs-ds")
    if not res.success:
        print("palette",len(palette),"LP status",res.status,flush=True)
        return None
    ids = list(np.flatnonzero(res.x>1e-8))
    def exact(ws):
        if any(w<=0 for w in ws):
            return False
        p = Counter()
        for i,w in zip(ids,ws):
            m,t,d = columns[i]
            for (u,e),v in pieces[m].items():
                p[t+u,d+e] += w*v
        return {k:v for k,v in p.items() if v} == R
    ws = [Fraction(float(res.x[i])).limit_denominator(100000) for i in ids]
    if not exact(ws):
        M = sp.Matrix(A[:,ids].toarray())
        sol = sp.linsolve((M,sp.Matrix(b.tolist())))
        ss = next(iter(sol))
        assert not any(v.free_symbols for v in ss)
        ws = [Fraction(int(v.p),int(v.q)) for v in ss]
    assert exact(ws)
    out = defaultdict(list)
    for i,w in zip(ids,ws):
        m,t,d = columns[i]
        out[m].append((t,d,w))
    print("EXACT decomposition: pool size, used masks, terms =",
          len(palette),len(out),len(ids),flush=True)
    return out

palettes = [
    [m for m in masks if m==tuple(6-i for i in reversed(m))],
    [m for m in masks if 12==sum(m)],
    [m for m in masks if max(m)-min(m)<=3],
    [m for m in masks if abs(sum(m)-12)<=3],
    masks
]
best = None
for p in palettes:
    best = attempt(p)
    if best is not None:
        break
if best is not None:
    for m in sorted(list(best),key=lambda m:len(best[m])):
        if m not in best or len(best)==1:
            continue
        cand = attempt([n for n in best if n!=m])
        if cand is not None:
            best = cand
    for m,ts in sorted(best.items()):
        print("mask",m,"nonzero (z degree,q degree,positive weight):",
              [(t,d,str(w)) for t,d,w in sorted(ts)],flush=True)

# Replace the numeric inverse-row checks from turn 4 with a polynomial
# identity valid for all r and j>=1: u=q^r, v=q^j. For j=0 triangularity
# gives the unit entry. Invalid terms at j=1,2 vanish via g(-1)=g(-2)=0.
q,u,v = sp.symbols("q u v")
ell = [1,1+q+q**2,q+q**2+q**3,q**3]
ab = [(4,5),(2,5),(1,4),(1,2)]
identity = sum((-1)**s*ell[s]*(1-u*q**a)*(1-u*q**b)*
               (1-v*q**(1-s))*(1-v*q**(2-s))*
               (1-u*v*q**(1+s))*(1-u*v*q**(2+s))
               for s,(a,b) in enumerate(ab))
assert sp.expand(identity)==0
print("k=3 inverse row: exact symbolic identity verified")
```
