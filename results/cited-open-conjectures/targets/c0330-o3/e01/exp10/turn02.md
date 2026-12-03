```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb
from sympy import symbols, expand

# Local certificates independent of the bag sizes: take one vertex per bag.
pairs = set(combinations(range(5), 2))
cycle = {(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)}
independent = [set(q) for h in range(6) for q in combinations(range(5), h)
               if not any(set(e) <= set(q) for e in cycle)]
print("C5 transversal: (vertices outside independent set, nonedges not internal to it):",
      sorted(set((5-len(q), sum(not set(e) <= q for e in pairs-cycle))
                 for q in independent)))
common = [j for j in (0, 1, 4)
          if all(tuple(sorted((j, x))) not in cycle for x in (2, 3))]
print("Common nonneighbor bags of an edge from bag 2 to bag 3:", common,
      "(bag 0 is a clique in the complement)")

# Verify the parameter-independent lower-bound algebra.
# r = number of components, t_i = order minus independence number,
# d = total independence number minus s, m = sum(t_i) + d.
# Each component has <= choose(t_i,2) + t_i*(d+1) - 4 complement edges
# if every insertion succeeds. The minimum over t_i >= 3 occurs at all 3:
# increasing t_i by one increases this lower bound on choose(m,2)-m-E
# by sum_{j != i} t_j - 2.
q, d = symbols("q d", integer=True)
r = q+2
lower = 9*r*(r-1)/2 - 2*r + d*(d-1)/2-d
assert expand(lower - (4 + q*(9*q+23)/2 + (d-1)*(d-2)/2)) == 0
print("For r=2+q and all t_i=3, certified lower bound on choose(m,2)-m-E:",
      "4 + q*(9*q+23)/2 + (d-1)*(d-2)/2")

# Direct independent check on repeated components: enumerate every actual
# three-vertex path, then maximize its center in the common neighborhood.
def center_max(C):
    n = len(C)
    full = (1 << n)-1
    G = [full & ~(v | (1 << i)) for i, v in enumerate(C)]
    @cache
    def alpha(mask):
        if not mask:
            return 0
        bit = mask & -mask
        x = bit.bit_length()-1
        return max(alpha(mask ^ bit), 1 + alpha(mask & G[x]))
    best = -1
    for b in range(n):
        for a, c in combinations((x for x in range(n) if (G[b] >> x) & 1), 2):
            best = max(best, alpha(G[a] & G[b] & G[c]))
    return best

for r in (2, 3, 4):
    n = 5*r
    C = [0]*n
    es = [(5*i+x, 5*i+y) for i in range(r) for x, y in sorted(cycle)]
    for x, y in es:
        C[x] |= 1 << y
        C[y] |= 1 << x
    old = center_max(C)
    after = Counter()
    for x, y in es:
        D = C.copy()
        D[x] ^= 1 << y
        D[y] ^= 1 << x
        after[center_max(D)] += 1
    s = old+1
    m = n-s
    print("r,n,k,s =", (r,n,3,s), "center before =", old,
          "after (maximum: multiplicity) =", dict(after),
          "host, conjectured edges =", (comb(n,2)-len(es), comb(s,2)+s*m+m//2))
```
