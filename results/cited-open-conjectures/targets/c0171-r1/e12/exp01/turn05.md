```python
from collections import Counter
import networkx as nx
import sympy as S

Q, rt = S.Rational, S.sqrt
p = S.symbols("p", integer=True, nonnegative=True)
A = lambda p: p*p + 10*p + 18
d = (p+5)**2
print("family: d-A(p), A(p+1)-d:", S.expand(d-A(p)), S.expand(A(p+1)-d))
print("one clique's R lower bound minus h:", S.expand((d-1)/2-(2*p+5)))

# h=i+1. The allowance uses the actual retained degrees, not outside leaves.
K = 1/rt(2) + 2*(1+rt(2))/rt(3)
# After subtracting the actual doubled tail, the ceiling is j+K-4/sqrt(d).
print("p>=1: minimum excess over j+11/4:",
      S.expand(K-Q(4,6)-Q(11,4)))
assert (K-Q(4,6)-Q(11,4)-Q(3,40)).is_positive
# For the very first step use d=27 instead: 18 <= d < 29.
gap0 = S.expand(K-4/rt(27) - (2+1/rt(2)))
print("p=0: excess over the first (tighter) interior ceiling:", gap0)
assert (gap0-Q(1,100)).is_positive

for P,D in [(0,27),(1,36),(2,49)]:
    j, i, h = 2+2*P, 4+2*P, 5+2*P
    H = nx.path_graph(h+1)
    U = list(range(h+1,h+D))
    V = list(range(h+D,h+2*D-2))
    H.add_edges_from(nx.complete_graph([1]+U).edges)
    H.remove_edge(1,U[-1])
    H.add_edge(0,U[0])
    H.add_edges_from(nx.complete_graph([i-1,i]+V).edges)
    G = H.copy()
    nx.add_path(G, [0]+list(range(-1,-h-1,-1)))
    G.add_edge(0,-h-1)
    levels = nx.single_source_shortest_path_length(H,0)
    weight = lambda es: sum(m/rt(ab) for ab,m in
                            Counter(G.degree[a]*G.degree[b] for a,b in es).items())
    outer = [(a,b) for a,b in H.edges if max(levels[a],levels[b])>i]
    assert outer == [(i,h)] and 2*weight(outer)==2/rt(D)
    s = sum(1/rt(G.degree[z]) for z in H[0])
    sr = sum(1/rt(G.degree[z]) for z in G[0] if z not in H)
    delta = (sr+1/rt(2))/rt(3)-(sr+s)/2
    ceiling = h-2+rt(2)+2*delta-2*weight(outer)
    assert S.simplify(ceiling-(j+K-4/rt(D)))==0
    balls = [max(G.degree[z] for z in H if 0<levels[z]<=2+2*a)
             for a in range(P+2)]
    assert balls==[D]*(P+2) and A(P)<=D<A(P+1)
    assert min(G.degree[z] for z in U+V)>=5
    assert nx.eccentricity(G,0)==nx.radius(G)==h
    assert nx.shortest_path_length(G,h,-h)==2*h
    assert (weight(G.edges)-h).is_positive
    print("p,n,r,D-balls,2W_out,exact R:",P,len(G),h,balls,2*weight(outer),weight(G.edges))
```
