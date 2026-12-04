```python
from fractions import Fraction as F
import networkx as nx
import sympy as sp

# Fold each ladder (j,b) to j+b. This sends every ladder edge to a
# path edge and preserves the two rims. Test whether the smaller image
# gives an upper bound for the entire diagonal, not just the LP samples.
def folded(s, h):
    m, t = 3*s, (9*s-1)//2
    d = [t-3, t-3, t-2]
    H = nx.Graph()
    def S(i,j): return ("S",i%m,j)
    def P(i,j): return ("P",i%m,j)
    for i in range(m):
        a, b = d[i%3], d[(i+1)%3]
        nx.add_path(H, [S(i,j) for j in range(a+1)])
        nx.add_path(H, [P(i,j) for j in range(h+2)])
        for end in (0,1):
            H.add_edge(S(i,end*a), P(i,end*h))
            H.add_edge(P(i,end*h+1), S(i+1,end*b))
    assert nx.check_planarity(H)[0]
    assert len(H) == m*(t+h)+s

    # Every cycle hits a spoke endpoint: deleting them leaves paths.
    # Three-sector rotation covers all endpoints with these six roots.
    roots = [S(i,e*d[i]) for i in range(3) for e in (0,1)]
    even_or_odd = []
    for u in roots:
        for v in list(H[u]):
            H.remove_edge(u,v)
            even_or_odd.append(1+nx.shortest_path_length(H,u,v))
            H.add_edge(u,v)
    girth = min(even_or_odd)
    # Both rims have odd length 2t+1, so ordinary girth 2t determines
    # odd girth exactly without another parity-cover traversal.
    assert girth == 2*t and 3*m == 2*t+1
    n = len(H)
    mad_upper = max(F(2), F(2*t*(n-2),(t-1)*n))
    chi_upper = 4*(2*t+1)/(2*(2*t+1)-mad_upper)
    assert chi_upper < F(2*t-1,t-1)
    return n, girth, 2*t+1, chi_upper

for s in (1,3,5,7,9,13):
    t = (9*s-1)//2
    results = [folded(s,h) for h in (t+1,t+2)]
    print("s =",s,"fold orders, girths, odd girths, rational upper bounds:",
          [tuple(map(str,r)) for r in results],flush=True)

# For an arbitrary t=4+x, check the exact uniform size inequality.
# 9*n <= (2*t+1)*(6*t+7) for both heights. The planar Euler bound
# at girth 2t is strictly below Corollary 1's density threshold
# precisely when n < 2*t*(2*t-1) (for the cyclic subgraphs).
x = sp.symbols("x", nonnegative=True)
t = x+4
margin = sp.Poly(9*2*t*(2*t-1)-(2*t+1)*(6*t+7),x)
assert all(c > 0 for c in margin.all_coeffs())
print("uniform size margin for x=t-4:",margin.as_expr())
```
