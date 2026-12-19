```python
import sympy as sp
import networkx as nx
from collections import Counter
from itertools import combinations

# Per-period deficit D satisfies 2R = 2k(p-D).
# For an edge with both degrees in [h,2t], put z=sqrt(h/(2t)).
# Its contribution to D is at most (2t/h^2)*[z(1-z)]^2.
z, t = sp.symbols("z t", real=True)
bad_edge = sp.reduce_inequalities(
    [z >= 0, z <= 1, (z*(1-z))**2 > sp.Rational(1, 16)], z)
assert bad_edge == sp.false

# A length-c clique has <= c^2 edges with h=c. Outside the cliques,
# a rim edge with unequal degrees must leave a clique endpoint outward:
# at most four such edges per period, with h=2.
D_bound = sp.simplify(2*t/8 + 4*t/(8*2**2))
# Shortcut all copies of the longer interval: the surviving even cycle
# has half-length k(p-t+1), and each omitted vertex sees both ends of
# a cycle edge. Thus (R-radius)/k >= t-1-D.
bad_gap = sp.reduce_inequalities([t >= 2, t-1-D_bound <= 0], t)
assert bad_gap == sp.false
print("edge-bound exceptions:", bad_edge, "D <=", D_bound,
      "gap/k >=", t-1-D_bound, "nonpositive cases for t>=2:", bad_gap)

# Independently verify the two tightest observed k=2 examples on the
# explicit finite graph, without endpoint maps or numerical radicals.
for p,a,b,s,k in [(4,1,2,1,2), (5,2,2,1,2)]:
    n = 2*k*p
    G = nx.cycle_graph(n)
    for j in range(2*k):
        for start,c in [(j*p,a), (j*p+s,b)]:
            G.add_edges_from(combinations([(start+i)%n for i in range(c+1)], 2))
    H = Counter(G.degree[u]*G.degree[v] for u,v in G.edges())
    R = sp.simplify(sum(m/sp.sqrt(q) for q,m in H.items()))
    ecc = nx.eccentricity(G)
    assert all(ecc[i] == ecc[i%p] for i in G)
    rad = min(ecc.values())
    print("(p,a,b,s,k)", (p,a,b,s,k), "full degree-product counts", sorted(H.items()),
          "R", R, "floor", sp.floor(R), "ecc by residue", [ecc[i] for i in range(p)],
          "radius", rad, "exact gap", sp.expand(R-rad))
```
