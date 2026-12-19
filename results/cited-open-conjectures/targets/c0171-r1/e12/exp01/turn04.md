```python
import sympy as S
import networkx as nx
from collections import Counter

q, r = S.Rational, S.sqrt
p = S.symbols("p", nonnegative=True)
A = p*p + 10*p + 18
B = A.subs(p, p+1)
C = 2*p + q(19,4)
c = q(9,20) + q(11,10)/A
# sqrt(B) <= y-7/(2*y), since B=y^2-7 and the RHS is positive.
y = p+6
print("interior scalar certificate 160*A*y*(A-C*(1+c*(y-7/(2*y)))):",
      S.cancel(160*A*y*(A-C*(1+c*(y-7/(2*y))))))
print("stronger charge certificate 4*(20*A-42-9*C*y):",
      S.expand(4*(20*A-42-9*C*y)))

# Small, exact interior witness: j=4, i=6, h=7 and both degree
# floors through j hold, but the next floor does not already hold.
H = nx.path_graph(8)
U, V = list(range(8,43)), list(range(43,77))
H.add_edges_from(nx.complete_graph([1]+U).edges)
H.remove_edge(1,U[-1])
H.add_edge(0,U[0])
H.add_edges_from(nx.complete_graph([5,6]+V).edges)
G = H.copy()
nx.add_path(G, [0]+list(range(-1,-8,-1)))
G.add_edge(0,-8)
ds = nx.single_source_shortest_path_length(H,0)
w = lambda a,b: 1/r(G.degree[a]*G.degree[b])
ws = lambda E: sum(m/r(d) for d,m in Counter(G.degree[a]*G.degree[b] for a,b in E).items())
tail = 2*ws([(a,b) for a,b in H.edges if max(ds[a],ds[b])>6])
inner = 2*ws([(a,b) for a,b in H.edges if a and b and max(ds[a],ds[b])<=6])
s = sum(1/r(G.degree[z]) for z in H[0])
sr = sum(1/r(G.degree[z]) for z in G[0] if z not in H)
delta = (sr+1/r(2))/r(3) - (sr+s)/2
ceiling = 5+r(2)+2*delta-tail
bounds = [5+(1+r(2))/r(2), q(27,4)]
print("n, radius, height, min off-path degree, ball maxima at 2,4,6:",
      len(G), nx.radius(G), max(ds.values()), min(G.degree[z] for z in U+V),
      [max(G.degree[z] for z in H if 0<ds[z]<=a) for a in [2,4,6]])
print("s, retained-s, doubled tail, raw-tail deficit:",s,sr,tail,S.simplify(r(2)-tail))
print("exact ceiling from cap failure less actual tail:", S.expand(ceiling))
print("excess over each proposed interior ceiling:",
      [S.expand(ceiling-b) for b in bounds])
assert S.simplify(ceiling-bounds[1]-q(3,40)).is_positive
print("actual double inner weight exceeds 2*20:", S.simplify(inner-40).is_positive)
print("exact R:", ws(G.edges))
print("actual R minus radius positive:", S.simplify(ws(G.edges)-7).is_positive)
```
