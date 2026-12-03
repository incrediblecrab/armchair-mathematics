```python
from collections import Counter
from math import isqrt
import networkx as nx
import sympy as sp

# Independently verify the six surviving minima, using the printed edge lists
# rather than chain weights or the search engine's radius routine.
rows = [
    (12, 6024, 22901, "04 05 06 12 13 17 23 24 25 34 35 45"),
    (13, 20648, 78587, "06 07 0a 16 17 18 24 25 2b 34 35 39 45 67 ab"),
    (14, 74697, 283786, "05 06 07 14 15 16 24 25 26 34 35 36 48 56"),
    (15, 285329, 1081612, "05 06 07 12 15 16 23 24 28 34 35 36 45 46 56"),
    (16, 1140183, 4313485, "06 07 0b 16 17 19 24 25 28 34 35 38 48 4c 58 5a 67 bc"),
    (17, 4759568, 17969599, "04 05 0b 14 15 19 26 27 28 2c 36 37 38 3a 45 67 68 78 bc"),
]
Q = 10**12
bounds = {}
for m, _, _, encoded in rows:
    G = nx.Graph()
    G.add_edges_from(tuple(int(v,16) for v in edge) for edge in encoded.split())
    deg = dict(G.degree())
    assert nx.is_connected(G) and G.number_of_edges() - sum(d == 2 for d in deg.values()) == m
    ecc = dict(nx.eccentricity(G))
    r = min(ecc.values())
    pairs = Counter(tuple(sorted((deg[u],deg[v]))) for u,v in G.edges())
    R = sum(sp.Integer(v)/sp.sqrt(a*b) for (a,b),v in pairs.items())
    S = sum(v*(1/sp.sqrt(a)-1/sp.sqrt(b))**2 for (a,b),v in pairs.items())
    assert sp.simplify(S + 2*R - len(G)) == 0
    direct = G.subgraph([v for v in G if deg[v] != 2])
    h = direct.number_of_edges() - len(direct) + nx.number_connected_components(direct)
    c = G.number_of_edges()-len(G)+1
    p = sum(d == 1 for d in deg.values())
    lo = sum(v*isqrt(Q*Q//(a*b)) for (a,b),v in pairs.items()) - Q*r
    hi = lo + G.number_of_edges()
    assert lo > 0 and (len(G)-2*r-p-c+h+2)*Q > 2*hi
    bounds[m] = (lo,hi)
    print(m, "p,c,h", (p,c,h), "ecc", [ecc[i] for i in sorted(G)],
          "gap", sp.expand(R-r), "gap interval numerators", (lo,hi))
closest = min(bounds, key=lambda m: bounds[m][0])
assert all(bounds[closest][1] < lo for m,(lo,hi) in bounds.items() if m != closest)
print("Closest survivor size:", closest, "interval denominator:", Q)
print("Direct-set and parity orbit totals:", sum(x[1] for x in rows), sum(x[2] for x in rows))

# Quantify the same h filter beyond the exhausted sizes. At fixed branch
# degree sum, concavity minimizes the cost at (3,...,3,D). Also
# m <= sum(branch degrees) - (b-1+h) since the branch kernel is connected.
def permitted(h,b,D):
    # (b-1)*sqrt(6) + sqrt(2D) < h+1+2b; intervals use integer square roots.
    q = Q
    while True:
        t = (h+1+2*b)*q
        x,y = isqrt(6*q*q),isqrt(2*D*q*q)
        lo = (b-1)*x+y
        hi = lo + (b-1)*(x*x!=6*q*q) + (y*y!=2*D*q*q)
        if lo >= t: return False
        if hi < t: return True
        q *= q

for h in range(5):
    opts = []
    b = 1
    while permitted(h,b,3):
        if h <= (b-1)*(b-2)//2:
            D = 3
            while permitted(h,b,D+1): D += 1
            opts.append((3*(b-1)+D-(b-1+h),b,D))
        b += 1
    print("h =",h,"certified kernel edge upper bound and maximizing (b,D):",max(opts))
```
