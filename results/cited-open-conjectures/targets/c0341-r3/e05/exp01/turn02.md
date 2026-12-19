```python
from pathlib import Path
from itertools import combinations, product
from collections import Counter
from fractions import Fraction
from time import monotonic
import runpy

root = Path("/home/runner/work/_temp/w/ico_split_n6kahvjl")
x = runpy.run_path(str(root / "experiment.py"))
pricing = root / "pricing.py"
pricing.write_text('''
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F
from functools import lru_cache
from math import lcm

@lru_cache(None)
def bits(n):
    return ((np.arange(1 << n, dtype=np.int32)[None,:]
             >> np.arange(n)[:,None]) & 1).astype(np.int8)

def price(P,n):
    # Normalize palette surplus a-2b to one. A mask records which
    # terminals use a given color. Each terminal must have mass (T-1)/2.
    B = bits(n)
    ok = np.ones(1 << n, dtype=bool)
    for u,v,l,_ in P:
        if l == 1:
            ok &= (B[u] & B[v]) == 0
    masks = np.flatnonzero(ok)
    B = B[:,masks]
    S = 1 - 2*B
    nonunit = [(i,u,v,l) for i,(u,v,l,_) in enumerate(P) if l != 1]
    # Even path 2q: b-r <= q. Odd path 2q+1: r <= q.
    # Both are equivalent to D_e x <= length, given Sx=1.
    D = np.array([B[u]^B[v]^(l&1) for i,u,v,l in nonunit], dtype=np.int8)
    L = np.array([l for i,u,v,l in nonunit], dtype=np.int64)
    R = linprog(-np.ones(len(masks)), A_eq=S, b_eq=np.ones(n),
                A_ub=D, b_ub=L, bounds=(0,None), method="highs-ds")
    if not R.success:
        raise ArithmeticError(R.message)
    supp = np.flatnonzero(R.x > 0)

    def integral(vals):
        fs = [F(float(t)).limit_denominator(1000000) for t in vals]
        den = lcm(*(f.denominator for f in fs))
        nums = [f.numerator*(den//f.denominator) for f in fs]
        dtype = np.int64 if (1+sum(abs(a) for a in nums))*100 < 2**62 else object
        return den, np.array(nums, dtype=dtype)

    p, mass = integral(R.x[supp])
    assert np.all(mass >= 0) and np.all(S[:,supp] @ mass == p)
    assert all(int(a) <= int(b)*p for a,b in zip(D[:,supp] @ mass,L))
    d, dual = integral(np.r_[-R.eqlin.marginals, -R.ineqlin.marginals])
    z,w = dual[:n],dual[n:]
    assert np.all(w >= 0) and np.all(z @ S + w @ D >= d)
    T = F(sum(map(int,mass)), p)
    assert T == F(sum(map(int,z)) + sum(int(a)*int(b) for a,b in zip(w,L)), d)
    cert = (p, [(int(masks[j]),int(a)) for j,a in zip(supp,mass) if a],
            d, list(map(int,z)), [(e[0],int(a)) for e,a in zip(nonunit,w) if a])
    return T,cert
''', encoding="ascii")
price = runpy.run_path(str(pricing))["price"]
T,_ = price(x["paths"](),12)
assert T == Fraction(15,2)
rows = []
for vs in combinations(x["V"],2):
    for cs in product(range(5), repeat=2):
        P = x["paths"](vs,cs,(5,5))
        W,A,m = x["independence"](P,14)
        rows.append((A,vs,cs))
rows.sort()
assert Counter(a for a,_,_ in rows) == {18:40,19:1085}

start = monotonic()
hist = Counter()
best = {}
for i,(A,vs,cs) in enumerate(rows):
    if i >= 40 and monotonic()-start > 210:
        break
    P = x["paths"](vs,cs,(5,5))
    T,cert = price(P,14)
    chi = 2*T/(T-1)
    hist[A,chi] += 1
    if A not in best or chi > best[A][0]:
        best[A] = (chi,vs,cs,cert)
    if i == 39:
        print("All 40 fixed-weight near misses, exact chi_f:",
              sorted((str(c),n) for (a,c),n in hist.items()), flush=True)
print("Exactly priced:",sum(hist.values()),"of",len(rows))
for A in sorted(best):
    chi,vs,cs,cert = best[A]
    print("A =",A,"distribution:",[(str(c),hist[A,c]) for c in sorted(c for a,c in hist if a==A)])
    print("Maximum:",str(chi),"splits:",vs,cs,"gap 7/3-chi:",str(Fraction(7,3)-chi))
    print("Matching certificate (mass denominator, mask:numerators, dual denominator, z, nonzero edge:w):",cert)
print("Strict fractional winners:",sum(count for (a,c),count in hist.items() if 3*c>7))
```
