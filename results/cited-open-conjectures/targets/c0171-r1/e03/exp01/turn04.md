```python
from fractions import Fraction as Z
from functools import lru_cache
from math import isqrt
import numpy as np
from scipy.optimize import linprog

# Select each branch independently with probability p on the shortest mask.
# Write a,h,l for its direct branch degree, pendant count, and remaining
# incidences. A length-two thread contributes 2p-p^2 to expected boundary;
# a return contributes 2p, so the same per-incidence lower bound works.
# For either component penalty use c(J)<=c(G[H]) and charge each selected
# vertex 1/(1+its selected direct degree). This upper-bounds c(G[H]).
ps = [Z(i,32) for i in range(1,33)]
S = 1 << 60

@lru_cache(None)
def fup(d,e):
    return Z((d+e)*S-2*isqrt(d*e*S*S), d*e*S)

@lru_cache(None)
def bern(a):
    return tuple((1-p)*(1-(1-p)**a)
                 - 2*(1-(1-p)**(a+1))/(a+1) for p in ps)

def scores(D,d,a,h):
    l = d-a-h
    return [b+p*h+(p-p*p/2)*l for b,p in zip(bern(a),ps)] + [
        Z(d-2,1+l+a*D),         # disjoint closed-star packing
        Z((D-2)*h,D)]           # max(Delta-2, total pendants-2)

def test(D):
    # Direct edges can split their Q cost unevenly: give each direct
    # incidence at degree d a budget z_d, with z_d+z_e >= f(d,e).
    # All local costs/scores are affine in h except the packing term.
    # Include every h, not just its endpoints.
    w = len(ps)+2
    nvar = w+D-2+1
    rows, rhs, locals_ = [], [], []
    def addrow():
        return np.zeros(nvar)
    for d in range(3,D+1):
        for a in range(d+1):
            for h in range(d-a+1):
                l = d-a-h
                vs = scores(D,d,a,h)
                q = h*fup(d,1)+l*fup(d,2)
                row = addrow()
                row[:w] = [-float(v) for v in vs]
                row[w+d-3] = a
                row[-1] = 1
                rows.append(row); rhs.append(-float(q))
                locals_.append((d,a,vs,q))
    for d in range(3,D+1):
        for e in range(d,D+1):
            row = addrow()
            row[w+d-3] -= 1
            row[w+e-3] -= 1
            rows.append(row); rhs.append(-float(fup(d,e)))
    eq = addrow()
    eq[:w] = 1
    obj = addrow()
    obj[-1] = -1
    res = linprog(obj,A_ub=np.asarray(rows),b_ub=rhs,A_eq=[eq],b_eq=[1],
                  bounds=[(0,1)]*w+[(None,None)]*(D-1), method="highs")
    assert res.success
    if res.x[-1] <= 0:
        print("Delta",D,"no positive-margin LP proposal; not a graph obstruction",
              "numerical optimum",round(res.x[-1],8))
        return False

    # Discard the solver's slack and budgets. Rationalize only the mixing
    # weights; recompute the largest permitted incidence budgets exactly.
    weights = [Z(round(max(0,x)*10**7),10**7) for x in res.x[:w]]
    weights[max(range(w),key=weights.__getitem__)] += 1-sum(weights)
    assert min(weights)>=0 and sum(weights)==1
    active = [(i,v) for i,v in enumerate(weights) if v]
    caps = {}
    standalone = []
    for d,a,vs,q in locals_:
        spare = sum(x*vs[i] for i,x in active)-q
        if a:
            cap = spare/a
            caps[d] = min(cap,caps.get(d,cap))
        else:
            standalone.append(spare)
    endpoint = min(standalone)
    pair,d,e = min((caps[d]+caps[e]-fup(d,e),d,e)
                   for d in caps for e in caps if e>=d)
    assert min(endpoint,pair) >= 0
    labels = [str(p) for p in ps]+["packing","pendants"]
    print("Delta",D,"certified all masks, signatures",len(locals_),
          "mixture",[(labels[i],str(x)) for i,x in active],
          "exact slack floors / 10^6 (a=0, direct pair)",
          (endpoint*10**6//1,pair*10**6//1), "tight pair",(d,e))
    return True

for D in range(3,26):
    if not test(D):
        break
```
