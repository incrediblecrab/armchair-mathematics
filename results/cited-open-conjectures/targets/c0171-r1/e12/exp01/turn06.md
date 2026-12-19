```python
from collections import Counter
import networkx as nx
import sympy as S

Q, rt = S.Rational, S.sqrt
def weight(G, E):
    return sum(m/rt(d) for d,m in Counter(G.degree[a]*G.degree[b] for a,b in E).items())
def positive(x):
    return S.expand(x).is_positive is True

# Exercise folding when two root-neighbors share an edge, some lose degree
# in the fold, some gain degree, and some belong to a separate component.
folds = components = lost = gained = arc_checks = root_repairs = 0
for d in (18, 27, 36):
    for separated in (False, True):
        for h in (4, 5, 8):
            G = nx.path_graph(h+1)
            U = list(range(h+1,h+d))
            G.add_edges_from(nx.complete_graph([1]+U).edges)
            G.add_edges_from((0,z) for z in U)
            G.add_edges_from((2,z) for z in U[:4])
            G.add_edges_from((3,z) for z in U[:2])
            if separated:
                V=list(range(h+d,h+d+6))
                G.add_edges_from(nx.complete_graph(V).edges)
                G.add_edges_from((0,z) for z in V)
            lev = nx.single_source_shortest_path_length(G,0)
            assert max(lev.values())==h
            N=set(G[0])
            E=[(a,b) for a,b in G.edges if a and b]
            W=weight(G,E)
            F=nx.Graph()
            def clone(a, sheet):
                return (a, 0 if a in N else sheet)
            for sheet in (0,1):
                F.add_edges_from((clone(a,sheet),clone(b,sheet)) for a,b in E)
            loss=S.expand(W-weight(F,F.edges)/2)
            M=rt(max(G.degree[z] for z in G if 0<lev[z]<=2))
            s=sum(1/rt(G.degree[z]) for z in N)
            # Multiply by s to avoid an unnecessary inversion of radicals.
            assert positive(4*M*s*loss-len(N)**2+2*s*s)
            assert nx.shortest_path_length(F,(h,0),(h,1))==2*(h-1)
            assert positive(weight(F,F.edges)-(h-2+rt(2)))
            folds+=1
            components+=not nx.is_connected(F)
            lost+=any(F.degree[z,0]<G.degree[z] for z in N)
            gained+=any(F.degree[z,0]>G.degree[z] for z in N)

            for v in [1,U[0],U[-1]]:
                D=G.degree[v]
                assert D>=18
                for j in sorted({max(2,lev[v]), h-1}):
                    i=min(j+2,h)
                    M=rt(max(G.degree[z] for z in G if 0<lev[z]<=i))
                    arcs=set()
                    for z in set(G[v])-{0}:
                        arcs.update((z,w) for w in set(G[z])-{0})
                        if 0 in G[z]:
                            assert (v,z) not in arcs
                            arcs.add((v,z))
                            root_repairs+=1
                    assert all(0<lev[a]<=i and 0<lev[b]<=i for a,b in arcs)
                    charge=weight(G,arcs)
                    lower=(20*D-42)/(9*M)
                    assert positive(charge-lower)
                    required=D/(1+M*(Q(9,20)+Q(11,10)/D))
                    assert positive(lower-required)
                    arc_checks+=1
print("folds, disconnected, some degree lost, some degree gained:",
      folds,components,lost,gained)
print("exact local arc checks, arcs used to repair omitted root incidences:",
      arc_checks,root_repairs)

# The upper bound on the root allowance is minimized at j=k=2:
# the j coefficient is nonnegative, and the k derivative is bounded below
# by (19/(16*sqrt(2))-1/2)/sqrt(k).
print("root budget base slack:",Q(3,4)-1/rt(2),
      "scaled derivative floor:",Q(19,16)/rt(2)-Q(1,2),
      "terminal additive slack:",Q(17,12)-rt(2))
```
