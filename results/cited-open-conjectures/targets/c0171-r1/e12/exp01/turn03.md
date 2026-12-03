```python
from collections import Counter
import networkx as nx
import sympy as S

Q, rt = S.Rational, S.sqrt
p, d = 7, 144
j, i = 2+2*p, 4+2*p
A = lambda p: p*p+10*p+18
weight = lambda counts: sum(n/rt(ab) for ab,n in counts.items())

# The retained side has a leaf and a path of length h, so it really
# is at least as tall as the cap. Both cap root-neighbors have degree 144.
for h in (20, 50, 100):
    G = nx.path_graph(h+1)
    U = list(range(h+1, h+d))
    V = list(range(h+d, h+2*d-2))
    G.add_edges_from(nx.complete_graph([1]+U).edges)
    G.remove_edge(1,U[-1])
    G.add_edge(0,U[0])
    G.add_edges_from(nx.complete_graph([i-1,i]+V).edges)
    cap = G.copy()
    nx.add_path(G, [0]+[-z for z in range(1,h+1)])
    G.add_edge(0,-h-1)

    dist = nx.single_source_shortest_path_length(cap,0)
    assert max(dist.values()) == h and nx.is_connected(cap.subgraph(set(cap)-{0}))
    assert nx.eccentricity(G,0) == h and nx.shortest_path_length(G,h,-h) == 2*h
    assert min(G.degree[v] for v in U+V) >= 5
    balls = [max(G.degree[v] for v in cap if 0<dist[v]<=2+2*q)
             for q in range(p+2)]
    assert all(balls[q]>=A(q) for q in range(p+1)) and balls[-1]<A(p+1)

    tail = 2*weight(Counter(G.degree[a]*G.degree[b] for a,b in cap.edges
                            if max(dist[a],dist[b])>i))
    assert S.simplify(tail-(h-i-2+rt(2)+rt(2)/12)) == 0
    s = sum(1/rt(G.degree[v]) for v in cap[0])
    retained_s = sum(1/rt(G.degree[v]) for v in G[0] if v not in cap)
    delta = (retained_s+1/rt(2))/rt(3)-(retained_s+s)/2
    # If compression failed, the exact total upper budget would be
    # 2W < h-2+sqrt(2)+2*delta. Subtract the actual doubled tail.
    ceiling = h-2+rt(2)+2*delta-tail
    gap1 = S.expand(S.radsimp(ceiling-(i-1+(1+rt(2))/rt(2))))
    gap2 = S.expand(S.radsimp(ceiling-(j+Q(11,4))))
    assert (gap1>gap2) == S.true and (gap2>Q(1,25)) == S.true
    margin = S.expand(weight(Counter(G.degree[a]*G.degree[b] for a,b in G.edges))-h)
    print("h, radius, R>radius:", h, h, margin>0,
          "tail:", tail, "excess over both proposed ceilings:",gap1,gap2)
print("j,i,incoming,next,actual ball maxima:",j,i,A(p),A(p+1),balls)
print("retained sum, root-neighbor sum, exact root allowance 2*delta:",
      retained_s,s,S.expand(delta*2))
```
