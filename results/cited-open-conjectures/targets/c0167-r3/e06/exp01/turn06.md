```python
from fractions import Fraction as Q
from math import comb, isqrt
from collections import Counter
import networkx as nx
import sympy as sp

# Finite residual from turn 5. Two disjoint connected sign components
# have spectral radii >= t. Grow them, one neighbor at a time, into a
# connected bipartition of all vertices; neither radius decreases.
# Thus every violation occurs among these two-core completions.
M = 2**24
x = sp.Symbol("x")
cores = {}
for h in nx.graph_atlas_g():
    k = len(h)
    if 2 <= k <= 6 and nx.is_connected(h):
        coeff = tuple(map(int, sp.Matrix(nx.to_numpy_array(h, dtype=int)).charpoly(x).all_coeffs()))
        cores.setdefault(k, []).append((tuple(h.edges()), coeff))

def shift_signs(coeff, q):
    # Coefficients of q.denominator^k * chi(X/q.denominator + q).
    a, b = q.numerator, q.denominator
    out = [1]
    bp = 1
    for c in coeff[1:]:
        bp *= b
        out = [out[0]] + [out[i]+a*out[i-1] for i in range(1,len(out))] + [a*out[-1]+c*bp]
    return [v > 0 for v in out if v]

def above(coeff, q):
    sig = shift_signs(coeff, q)
    return sum(a != b for a,b in zip(sig,sig[1:]))

profiles = []
totals = Counter()
for n in range(5,11):
    Lmax = min(Q(57,16), Q(n-1,2))
    t0 = Q(isqrt((n-1)*M*M),M)-1
    for m in range(n-1, 17):
        q = max(t0, Q(m)/Lmax-1)
        for k in range(2,n//2+1):
            j = n-k
            if k-1 <= q:
                continue
            assert j <= 6
            left = [(i,e) for i,(e,c) in enumerate(cores[k]) if above(c,q)]
            right = [(i,e) for i,(e,c) in enumerate(cores[j]) if above(c,q)]
            for i,e in left:
                for h,f in right:
                    if k == j and i > h:
                        continue
                    r = m-len(e)-len(f)
                    if 1 <= r <= k*j:
                        profiles.append((n,m,k,i,h,r))
                        totals[n,m] += comb(k*j,r)
print("Core counts by size:", {k:len(v) for k,v in cores.items()})
print("Feasible core profiles:", len(profiles))
print("Labeled cross-edge completions:", sum(totals.values()))
for n in range(5,11):
    print("n =",n, "counts by m:", {m:c for (v,m),c in totals.items() if v==n})
print("Maximum cross-edge budget:",max((p[-1] for p in profiles),default=0))
```
