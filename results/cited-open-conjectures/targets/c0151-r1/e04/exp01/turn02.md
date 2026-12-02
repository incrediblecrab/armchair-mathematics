```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from fractions import Fraction as F
import networkx as nx
import numpy as np
from scipy.optimize import linprog

E = list(combinations(range(7), 2))
ends = [(1 << a) | (1 << b) for a,b in E]
stars = [sum(1 << i for i,e in enumerate(ends) if e & (1 << a)) for a in range(7)]
tri = [sum(1 << i for i,e in enumerate(ends) if e & t == e)
       for t in (sum(1 << a for a in z) for z in combinations(range(7),3))]
indep = stars + tri
match = [sum(1 << i for i in z) for z in combinations(range(21),3)
         if (ends[z[0]] | ends[z[1]] | ends[z[2]]).bit_count() == 6]

@lru_cache(None)
def cover(s, c):
    if not s:
        return True
    if not c:
        return False
    v = s & -s
    return any(cover(s & ~a, c-1) for a in indep if a & v)

def rlt(B):
    k = len(B)
    i,j = np.triu_indices(k)
    # Rows are linear forms known nonnegative on the occupied-degree polytope.
    H = np.vstack((np.eye(k, dtype=int), 9*B-4))
    a,b = np.triu_indices(2*k)
    a,b = a[b >= k], b[b >= k]
    L = (H[a[:,None],i]*H[b[:,None],j] + H[a[:,None],j]*H[b[:,None],i]).T
    t = 2*B[i,j]
    lp = linprog(np.r_[np.zeros(len(a)),1], A_ub=np.column_stack((L,-2*np.ones(len(i)))),
                 b_ub=-t, bounds=(0,None),method="highs")
    assert lp.success
    # The LP suggests multipliers only. Check the coefficient bound over Q.
    idx = np.flatnonzero(lp.x[:-1] > 1e-10)
    mul = np.array([F(float(lp.x[h])).limit_denominator(100000) for h in idx], dtype=object)
    assert all(v >= 0 for v in mul)
    return max(t + L[:,idx].astype(object) @ mul) * F(1,2)

summary, residual, worst, misses = Counter(), [], {}, Counter()
for g in nx.graph_atlas_g():
    if len(g) != 7:
        continue
    mask = sum(1 << i for i,e in enumerate(E) if g.has_edge(*e))
    triangles = [t for t in match if t & mask == t]
    if not triangles or any(all(t & s for t in triangles) for s in indep):
        continue
    ids = [i for i in range(21) if mask >> i & 1]
    B = np.array([[int(not (ends[i] & ends[j])) for j in ids] for i in ids])
    chi = 4 if cover(mask,4) else 5
    cutoff = F(4*chi,9*(chi-1))
    ub = rlt(B)
    summary[chi, "certified" if ub <= cutoff else "unresolved"] += 1
    if ub > cutoff:
        residual.append((mask,len(ids),chi,ub))
        misses[len(ids),chi] += 1
    else:
        worst[chi] = max(worst.get(chi,F(0)),ub)
print("All 401 surviving support orbits: quadratic density certificates by exact chromatic number",dict(summary))
print("Largest certified density bound by chi:",worst)
print("Unresolved by (cells,chi):",sorted(misses.items()))
print("Unresolved (lexicographic pair mask, cells, chi, rational upper bound):")
print([(hex(m),k,c,str(u)) for m,k,c,u in residual])
```
