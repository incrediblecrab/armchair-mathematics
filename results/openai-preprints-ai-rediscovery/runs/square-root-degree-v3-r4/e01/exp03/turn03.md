```python
from math import comb
from itertools import combinations
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp

def optimize(k, orbit):
    bits = list(range(64))
    es = [(-1 if i < k else 1) for i in range(6)]
    def key(t):
        return ((t % (1 << k)).bit_count(), (t >> k).bit_count()) if orbit else t
    keys = list(dict.fromkeys(map(key,bits)))
    ix = [keys.index(key(t)) for t in bits]
    def row(coeff):
        return np.bincount(ix, weights=coeff, minlength=len(keys))
    W = [3**(6-t.bit_count()) for t in bits]
    A = [4*sum(es[i] for i in range(6) if t>>i&1)-sum(es) for t in bits]
    M = [row(W)]
    rhs = [1024]
    # In orbit mode each variable is the orbit *mean*; impose integrality
    # after changing variables to orbit counts. Each fourth face equality
    # survives averaging over permutations within each sign class.
    seen = set()
    for I in combinations(range(6),4):
        mask = sum(1<<i for i in I)
        for base in bits:
            if base & mask: continue
            r = row([(-1)**((t&mask).bit_count()) if t & ~mask == base else 0 for t in bits])
            if tuple(r) not in seen:
                seen.add(tuple(r)); M.append(r); rhs.append(0)
    # Exact bias implies g(1,...,1)=1, by reduction modulo 3.
    M.append(row([int(t==63) for t in bits])); rhs.append(1)
    sizes = row([1]*64)
    obj = row([w*a for w,a in zip(W,A)])/sizes
    res = milp(-obj,integrality=np.ones(len(keys)), bounds=Bounds(0,sizes),
               constraints=LinearConstraint(np.array(M)/sizes,rhs,rhs),
               options={'time_limit':25})
    if res.x is None:
        print(k,orbit,res.message,flush=True)
        return
    x = np.rint(res.x).astype(int)
    print(k,'orbit' if orbit else 'full','opt' if res.success else 'incumbent',
          round(obj@x/3),'upper',round(-res.mip_dual_bound/3,4),flush=True)
    if not orbit:
        g = x[ix]
        d = [sum((-1)**((s^t).bit_count())*int(g[t]) for t in bits if t&s==t) for s in bits]
        assert all(not d[s] for s in bits if s.bit_count()>3)
        B = [sum(3**(5-t.bit_count())*int(g[t|1<<i]-g[t]) for t in bits if not t>>i&1) for i in range(6)]
        assert all(z%64==0 for z in B) and sum(int(g[t])*W[t] for t in bits)==1024
        print("  monomials",[(s,z) for s,z in enumerate(d) if z],
              "B/64",[z//64 for z in B],flush=True)

for k in range(7):
    optimize(k,True)
for k in range(7):
    optimize(k,False)
```
