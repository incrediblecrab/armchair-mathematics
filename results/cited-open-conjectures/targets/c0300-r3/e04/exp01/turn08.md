```python
from itertools import combinations
from fractions import Fraction
import networkx as nx

# Do both obstruction thresholds remain sharp when the terminals are
# the ONLY degree-two vertices? Construct pinned examples from the
# six-vertex theta and check matching primal and dual LP certificates.

def colors(*indices):
    return sum(1 << i for i in indices)

theta_edges = [(0,4),(4,1),(0,5),(5,1),(0,2),(2,3),(3,1)]
x,q = 4,5
base = [colors(4,5,6), colors(4,5,7), colors(0,1,7),
        colors(2,3,6), colors(0,1,2), colors(0,1,3)]

def open_prism(G,k):
    assert k >= 4 and k % 2 == 0
    o = len(G)
    for row in (0,1):
        for i in range(k):
            G.add_edge(o+row*k+i,o+row*k+(i+1)%k)
    for i in range(1,k):
        G.add_edge(o+i,o+k+i)
    return o

def high_piece(k):
    G = nx.Graph(theta_edges)
    o = open_prism(G,k)
    G.add_edges_from([(2,o),(3,o+k)])
    col = base + [base[3] if (row+i)%2==0 else base[2]
                  for row in (0,1) for i in range(k)]
    top = col.copy()
    top[q] = col[x]
    return G,col,top

def low_piece(k,m):
    G,col,_ = high_piece(k)
    y = len(G)
    G.add_edge(q,y)
    o = open_prism(G,m)
    root = o+2*m
    G.add_edges_from([(o,root),(root,o+m),(root,y)])
    cap = [colors(0,1,2) if (row+i)%2==0 else colors(3,4,5)
           for row in (0,1) for i in range(m)]
    cap[0],cap[m] = colors(0,1,6),colors(3,4,6)
    cap.append(colors(2,5,7))
    perm = [2,4,0,5,6,1,7,3]
    cap = [sum(1<<perm[j] for j in range(8) if a>>j&1) for a in cap]
    assert cap[-1]==col[q]
    return G,y,col+[colors(4,5,6)]+cap,col+[colors(2,4,5)]+cap

def independent_masks(G,vertices):
    vertices = list(vertices)
    ix = {v:i for i,v in enumerate(vertices)}
    edges = [(1<<ix[a])|(1<<ix[b]) for a,b in G.subgraph(vertices).edges]
    return [s for s in range(1<<len(vertices)) if all(s&e!=e for e in edges)]

def check_graph(G,x,y):
    assert set(G)==set(range(len(G))) and nx.is_connected(G)
    assert not G.has_edge(x,y) and not any(nx.triangles(G).values())
    assert all(G.degree(v)==(2 if v in (x,y) else 3) for v in G)
    K = G.copy()
    K.add_edge(x,y)
    assert nx.check_planarity(K)[0]
    parent = nx.MultiGraph(G)
    for v in (x,y):
        a,b = list(parent[v])
        assert a!=b
        parent.remove_node(v)
        parent.add_edge(a,b)
    assert nx.check_planarity(parent)[0] and all(d==3 for _,d in parent.degree())
    return max(parent.number_of_edges(a,b) for a,b in parent.edges())

def check_distribution(G,C):
    assert len(C)==len(G) and all(0<=c<256 and c.bit_count()==3 for c in C)
    assert all(C[a]&C[b]==0 for a,b in G.edges)

def complete(G,C,terminal_path,internal_colors,tight):
    K = G.copy()
    nx.add_path(K,terminal_path)
    assert nx.check_planarity(K)[0] and not any(nx.triangles(K).values())
    assert max(dict(K.degree()).values())==3
    check_distribution(K,C+internal_colors)
    assert len(tight)==8
    alpha = max(s.bit_count() for s in independent_masks(K,tight))
    assert alpha==3
    return Fraction(len(tight),alpha)

# Exact dual inequalities: one on the theta, one on the theta plus a
# neighbor of q. They are pointwise on every independent set, so remain
# valid in every extension. Probabilities below are not rounded.
T = nx.Graph(theta_edges)
for s in independent_masks(T,range(6)):
    both = (s>>x&1)*(s>>q&1)
    assert s.bit_count()-2 <= both <= (s>>x&1)
T.add_edge(q,6)
for s in independent_masks(T,range(7)):
    both = (s>>x&1)*(s>>6&1)
    assert 0 <= both <= 2-(s & (63^(1<<x))).bit_count()
high_dual = (6*Fraction(3,8)-2,Fraction(3,8))
low_dual = (Fraction(0),2-5*Fraction(3,8))

for k,m in [(4,4),(4,6),(6,4),(6,8),(10,12)]:
    A,P,R = high_piece(k)
    multA = check_graph(A,x,q)
    for C in (P,R):
        check_distribution(A,C)
    la = tuple(Fraction((C[x]&C[q]).bit_count(),8) for C in (P,R))
    assert la==high_dual
    n = len(A)
    chiA = complete(A,P,[x,n,n+1,q],[colors(3,6,7),colors(2,4,5)],
                    [*range(6),n,n+1])

    H,y,P,R = low_piece(k,m)
    multH = check_graph(H,x,y)
    for C in (P,R):
        check_distribution(H,C)
    lh = tuple(Fraction((C[x]&C[y]).bit_count(),8) for C in (P,R))
    assert lh==low_dual
    z = len(H)
    chiH = complete(H,R,[x,z,y],[colors(3,6,7)],[*range(6),y,z])
    print("k,m",k,m,"high: n,[L,U],closure chi_f",n,tuple(map(str,la)),str(chiA),
          "low: n,[L,U],closure chi_f",z,tuple(map(str,lh)),str(chiH),
          "max parent multiplicities",multA,multH)
    if k==m==4:
        print("smallest constructed high: edges",sorted(tuple(sorted(e)) for e in A.edges),
              "terminals",x,q)
        print("smallest constructed low: edges",sorted(tuple(sorted(e)) for e in H.edges),
              "terminals",x,y,"endpoint color masks",P,R)
```
