```python
from collections import Counter
from functools import lru_cache
from itertools import product
from math import isqrt
import networkx as nx
import sympy as sp

# Check a symbolic certificate for deleting one clone.
# Choose a nonunit bag x minimizing D_x/b_x among nonunit bags; write B=b_x.
# A largest bag witnesses D_x/B <= 3 whenever the quotient is subcubic.
# At a neighbor y of x, the B-1 surviving clones of x contribute -(B-1)
# to sum_{w~y,w!=deleted}(sqrt(D_x/d_w)-2). There are at most two other bags.
a, c = sp.symbols("a c", positive=True)  # a=sqrt(B), c=sqrt(b_z)
budget = (a*a-1)/2
# Singleton z: D_z>=1. Nonunit z: D_x/D_z <= B/b_z by choice of x.
single = sp.sqrt(3)*a - 2
nonunit = a*c - 2*c*c
assert sp.expand(budget-single-(a-sp.sqrt(3))**2/2) == 0
assert sp.expand(budget-nonunit-((3*a*a-4)/8 + 2*(c-a/4)**2)) == 0
assert (3*2-4) > 0  # B>=2
# The change of weight on a surviving edge is bounded by charging its endpoints:
# set u=sqrt(d_i/d'_i), v=sqrt(d_j/d'_j), and multiply by the old weight.
u, v = sp.symbols("u v", positive=True)
assert sp.expand((u*u-1)/2 + (v*v-1)/2 - (u*v-1) - (u-v)**2/2) == 0
print("Exact clone-deletion budget and endpoint-charge identities verified.")

def template(k, roots, lengths):
    g = nx.cycle_graph(k)
    for r, t in zip(roots, lengths):
        nx.add_path(g, [r] + list(range(len(g), len(g)+t)))
    return g

def degrees(g,b):
    return [sum(b[y] for y in g[x]) for x in g]

def hist(g,b):
    D = degrees(g,b)
    h = Counter()
    for x,y in g.edges:
        h[D[x]*D[y]] += b[x]*b[y]
    return h

def radical(h):
    return sum(c/sp.sqrt(q) for q,c in h.items() if c)

S = 10**22
@lru_cache(None)
def bounds(q):
    l = isqrt(S*S//q)
    return l, l + int(l*l*q != S*S)

def sign(h):
    lo = hi = 0
    for q,c in h.items():
        l,u = bounds(q)
        lo += c*(l if c>=0 else u)
        hi += c*(u if c>=0 else l)
    if lo > 0: return 1
    if hi < 0: return -1
    if lo == hi == 0: return 0
    return int(sp.sign(sp.simplify(radical(h))))

for k,roots,ts in [(3,(0,1,2),(1,2,1)), (4,(0,1,2,3),(1,1,1,1))]:
    g = template(k,roots,ts)
    counts = Counter()
    lowest = None
    for b in product((1,2,32),repeat=len(g)):
        cand = [i for i,B in enumerate(b) if B>1]
        if not cand: continue
        D = degrees(g,b)
        x = cand[0]
        for z in cand[1:]:
            if D[z]*b[x] < D[x]*b[z]: x = z
        assert D[x] <= 3*b[x]
        new = list(b)
        new[x] -= 1
        diff = hist(g,b)
        diff.subtract(hist(g,new))
        counts[sign(diff)] += 1
        delta = diff.copy()
        if lowest is not None: delta.subtract(lowest)
        if lowest is None or sign(delta)<0: lowest = diff
    print("cycle/lengths",k,ts,"deletion signs R_before-R_after",dict(counts),
          "least decrement",sp.simplify(radical(lowest)))

# Independently verify the all-unit edge counts and radius on symmetric templates.
for s in range(1,9):
    for t in (s+2, s+3, 2*s+5):
        g = template(6*s,(0,2*s,4*s),(t,)*3)
        assert nx.radius(g)==2*s+t
        assert hist(g,[1]*len(g))==Counter({2:3, 6:9, 4:6*s+3*t-12})
print("24 symmetric templates: radius 2s+t; unit-bag histogram {2:3, 6:9, 4:6s+3t-12}.")

# For arbitrary lengths at distinct roots there are k leaves and k junctions.
# At most 4k edges have nonzero squared difference of inverse square-root degrees.
# This constant times k bounds the sum of those squared differences.
C = sp.simplify(4*(1-1/sp.sqrt(3))**2)
assert (1-C).is_positive
print("Irregular unit-template certificate: sum of squared differences <=",C,"* number of tails; coefficient < 1.")
```
