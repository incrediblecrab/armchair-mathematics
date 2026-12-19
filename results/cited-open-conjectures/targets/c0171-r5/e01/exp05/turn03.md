```python
from itertools import combinations
from math import isqrt
from collections import Counter
import networkx as nx
import sympy as sp

# Check the local structure needed to remove arbitrarily large clique bags.
G = nx.complete_graph(3)
for i in range(3):
    G.add_edges_from((3+i, j) for j in range(3) if j != i)

def is_clique(G, vs):
    return all(G.has_edge(x, y) for x, y in combinations(vs, 2))

def check_local(G):
    for u in G:
        for v in G[u]:
            # Equivalent to claw-freeness: any two such x,y must be adjacent.
            assert is_clique(G, set(G[u]) - set(G[v]) - {v})
    assert max(dict(G.degree()).values()) <= 4

check_local(G)
for i in range(3):
    tip = 3+i
    for _ in range(4):
        # Appending at a tip with clique neighborhood cannot introduce a claw;
        # the new tip again has a clique neighborhood, giving the induction.
        assert is_clique(G, G[tip])
        new = len(G)
        G.add_edge(tip, new)
        tip = new
        check_local(G)
print("Core is claw-free; arm extension preserves this. Maximum template degree: 4.")

# For v in a largest bag of size s, neighbor x in an external bag of size t:
# D_v <= 4s+t-1 and d_x >= s+t-1. Thus all neighbors of v have d_x >= D_v/4.
s,t = sp.symbols("s t", integer=True, positive=True)
assert sp.expand(4*(s+t-1) - (4*s+t-1)) == 3*(t-1)

# For an external neighbor u of v, nonneighbors of v in N(u)\{v}
# form one clique, also after true-twin expansion. Against its possible
# positive surplus, there are s-1 twins with surplus -1 each.
# The bad clique of size t costs at most sqrt(D*t)-2*t <= D/8.
x,y = sp.symbols("x y", nonnegative=True)  # x=sqrt(D), y=sqrt(t)
assert sp.expand(x*x/8 - (x*y-2*y*y) - 2*(y-x/4)**2) == 0
assert sp.expand(8*(s-1) - (5*s-1)) == 3*(s-3)+2  # s>=3
assert sp.factor((2*t+1)**2-9*t) == (t-1)*(4*t-1)  # s=2: D<=9
print("Largest-bag deletion budgets certified for all s>=2 and all clique sizes t.")

# Compute a single arm's exact contribution directly from the defining edge sum.
# For l>=2, extending the arm inserts one extra (2,2) edge into its degree histogram.
def histogram(l):
    g = nx.complete_graph(3)
    for i in range(3):
        g.add_edges_from((3+i,j) for j in range(3) if j != i)
    tip = 3
    for k in range(l):
        g.add_edge(tip, 6+k)
        tip = 6+k
    arm = {3, *range(6,6+l)}
    return Counter(tuple(sorted((g.degree(u),g.degree(v)))) for u,v in g.edges()
                   if u in arm or v in arm)

H = [histogram(l) for l in range(5)]
assert H[3] == H[2]+Counter({(2,2):1}) and H[4] == H[3]+Counter({(2,2):1})
h = [sp.simplify(sum(n/sp.sqrt(a*b) for (a,b),n in H[l].items())-sp.Rational(l,2))
     for l in range(3)]
print("Per-arm residuals R_arm - l/2 for l=0,1,>=2:",h)

# Enclose the residuals and margins using integer square roots only.
Q = 10**8
def enclosure(expr):
    expr = sp.expand(expr)
    lo = hi = expr.as_coeff_Add()[0]*Q
    for d in (2,3,6):
        b = expr.coeff(sp.sqrt(d))
        k = isqrt(d*Q*Q)
        lo += min(b*k,b*(k+1))
        hi += max(b*k,b*(k+1))
    assert sp.expand(expr-expr.as_coeff_Add()[0]-
                     sum(expr.coeff(sp.sqrt(d))*sp.sqrt(d) for d in (2,3,6))) == 0
    return lo/Q, hi/Q

assert all(enclosure(h[j]-h[1])[0] > 0 for j in (0,2))
# For unequal lengths, radius <= (A+B)/2+3/2. For A=B=C>=1,
# radius = C+2 <= (A+B+C)/2+3/2. The central triangle contributes 3/4.
positive = sp.simplify(3*h[1]-sp.Rational(3,4))
bare = sp.simplify(3*h[0]+sp.Rational(3,4)-2)
assert enclosure(positive-bare)[0] > 0 and enclosure(bare)[0] > 0
print("Sharp minimum for nonzero length triples:",positive,"at (1,1,1)")
print("Sharp overall minimum:",bare,"at (0,0,0)")
```
