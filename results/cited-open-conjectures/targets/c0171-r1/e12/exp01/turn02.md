```python
import sympy as S
import networkx as nx

Q, sq = S.Rational, S.sqrt
D, M = S.symbols("D M", positive=True)
print("Local charging: M times twice the internal weight, counting arcs from")
print("each nonroot neighbor u of v and also the distinct reverse arc v->u.")
print("The reverse arc replaces the one potentially omitted arc u->root.")
print("At most 3 protected neighbors including the root; at least D-3 off-path.")
print("uniform charge with the root omitted:", S.expand((D-3)*Q(20,9)+2))
print("charge-to-required slack:", S.factor(((20*D-42)/9)*(Q(9,20)+Q(11,10)/D)-D))
print("k=2 seed: integer roundup", S.ceiling(Q(1089,64)), "versus", 18)
print("k>=3 seed slack over 18:", Q(289,16)-18)
print("j-budget at j=k=2:", Q(19,4)-(3+(1+sq(2))/sq(2)))
print("derivative lower-bound coefficient:", Q(19,16)/sq(2)-Q(1,2))

# Is a deficient raw interior tail possible even with the incoming degree
# floor met, the *next* degree floor not met, and arbitrarily large h-i?
# Root 0 has k=2; a root neighbor starts a clique of degree-18 vertices
# in the 2-ball.  Raise the degree at vertex 4 via a second clique on
# the *inside* of the cut.  Keep the entire outside a bare path.
for h in (5,6,9,20):
    G = nx.path_graph(h+1)
    U = list(range(h+1,h+19))
    G.add_edges_from(nx.complete_graph(U).edges)
    G.add_edge(0,U[0])
    V = list(range(h+19,h+37))
    G.add_edges_from(nx.complete_graph(V).edges)
    G.add_edges_from((3,z) for z in V)
    G.add_edges_from((4,z) for z in V)
    dist=nx.single_source_shortest_path_length(G,0)
    w=lambda a,b: 1/sq(G.degree[a]*G.degree[b])
    k=G.degree[0]
    maxd=lambda i:max(G.degree[z] for z in G if 0<dist[z]<=i)
    tail=S.simplify(2*sum(w(a,b) for a,b in G.edges if max(dist[a],dist[b])>4))
    need=h-4-1+sq(2)
    s=sum(1/sq(G.degree[z]) for z in G[0])
    s0=Q(k-1,2)+1/sq(2)
    # Exact compression constants for ell=2 outside leaves, not just s0.
    orig_root=(2+s)/sq(k+2)
    repl_root=(2+1/sq(2))/sq(3)
    exact_saved=S.simplify(2*s0/sq(k)-2*(repl_root-orig_root))
    print("h,k,D2,D4,min-off:",h,k,maxd(2),maxd(4),min(G.degree[z] for z in U+V),
          "raw tail deficit:",S.simplify(need-tail),
          "deficit after exact root slack:",S.simplify(need-tail-exact_saved))
```


